#!/usr/bin/env python3
"""Fast static, hygiene, link, and axiom audit for collatz-lean.

Pure Python 3 standard library. Intended for local pre-PR checks and GitHub Actions CI.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FROZEN_STATEMENT = Path("Collatz/Statement.lean")
FROZEN_STATEMENT_SHA256 = (
    "9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f"
)

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Legacy Waves 1-11 modules that predate the targeted-import policy.
# Do NOT add new files here; all new modules must use targeted Mathlib imports.
LEGACY_MONOLITHIC_MATHLIB_ALLOWLIST = frozenset(
    {
        "Collatz/Theory/EffectiveIrrationality.lean",
        "Collatz/Wave5/CycleForcingAlgebraic.lean",
        "Collatz/Wave10/BaseSixCAAndWavefrontForcing.lean",
        "Collatz/Wave10/TwoAdicConjugacyAndTransfer.lean",
        "Collatz/Wave11/ArchimedeanSignAndPadicBaker.lean",
        "Collatz/Wave11/CunninghamCRTForcing.lean",
        "Collatz/Wave11/SmoothFactorAndChamberlandForcing.lean",
    }
)

TOP_LEVEL_DOCS = (
    "README.md",
    "docs/STATUS.md",
    "CONTRIBUTING.md",
    "AGENTS.md",
    "research/README.md",
    "research/CONTRIB_LEDGER.md",
    "scripts/README.md",
)

FORBIDDEN_TOKEN_RE = re.compile(r"\b(sorry|admit|native_decide)\b")
CUSTOM_AXIOM_RE = re.compile(
    r"^\s*(?:(?:private|protected|local|scoped|noncomputable|unsafe)\s+)*axiom\b",
    re.MULTILINE,
)
MONOLITHIC_IMPORT_RE = re.compile(r"^\s*import\s+Mathlib\s*$", re.MULTILINE)
ROOT_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", re.MULTILINE)
ABS_PATH_RE = re.compile(r"(?:/home/|/Users/)[A-Za-z0-9_.-]+")
MD_LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
AXIOM_LINE_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
NO_AXIOM_LINE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def strip_lean_comments_and_strings(source: str) -> str:
    """Return Lean source with line/block comments and string literals blanked out.

    Preserves newlines so line numbers remain accurate for diagnostics.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if nxt != "\n" else "\n")
                out.append(" ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_frozen_statement() -> list[str]:
    stmt_path = ROOT / FROZEN_STATEMENT
    if not stmt_path.is_file():
        return [f"Missing frozen target: {FROZEN_STATEMENT}"]
    digest = hashlib.sha256(stmt_path.read_bytes()).hexdigest()
    if digest != FROZEN_STATEMENT_SHA256:
        return [
            (
                f"{FROZEN_STATEMENT} SHA-256 mismatch: got {digest}, "
                f"expected {FROZEN_STATEMENT_SHA256}"
            )
        ]
    return []


def check_lean_sources() -> tuple[list[str], int]:
    errors: list[str] = []
    collatz_dir = ROOT / "Collatz"
    lean_files = sorted(collatz_dir.rglob("*.lean"))
    root_file = ROOT / "Collatz.lean"

    if not root_file.is_file():
        errors.append("Missing root library file: Collatz.lean")
        root_imports: set[str] = set()
    else:
        root_text = strip_lean_comments_and_strings(
            root_file.read_text(encoding="utf-8")
        )
        root_imports = set(ROOT_IMPORT_RE.findall(root_text))

    module_imports: dict[str, set[str]] = {}
    all_lean = ([root_file] if root_file.is_file() else []) + lean_files
    for path in all_lean:
        rel = path.relative_to(ROOT).as_posix()
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)

        for match in FORBIDDEN_TOKEN_RE.finditer(cleaned):
            lineno = cleaned.count("\n", 0, match.start()) + 1
            errors.append(
                f"{rel}:{lineno}: forbidden Lean construct '{match.group(1)}'"
            )

        for match in CUSTOM_AXIOM_RE.finditer(cleaned):
            lineno = cleaned.count("\n", 0, match.start()) + 1
            errors.append(f"{rel}:{lineno}: custom 'axiom' declaration is forbidden")

        if path != root_file:
            mod_name = rel[:-5].replace("/", ".")
            module_imports[mod_name] = {
                imp for imp in ROOT_IMPORT_RE.findall(cleaned) if imp.startswith("Collatz.")
            }

            if (
                rel not in LEGACY_MONOLITHIC_MATHLIB_ALLOWLIST
                and MONOLITHIC_IMPORT_RE.search(cleaned)
            ):
                errors.append(
                    f"{rel}: monolithic 'import Mathlib' is forbidden in new modules; "
                    "use targeted Mathlib.* imports"
                )

    reachable: set[str] = set()
    stack = [imp for imp in root_imports if imp.startswith("Collatz.")]
    while stack:
        mod = stack.pop()
        if mod in reachable:
            continue
        reachable.add(mod)
        for nxt in module_imports.get(mod, ()):
            if nxt not in reachable:
                stack.append(nxt)

    for path in lean_files:
        rel = path.relative_to(ROOT).as_posix()
        mod_name = rel[:-5].replace("/", ".")
        if mod_name not in reachable:
            errors.append(
                f"{rel}: module '{mod_name}' is not reachable from Collatz.lean"
            )

    return errors, len(lean_files)


def list_tracked_files() -> list[Path]:
    try:
        out = subprocess.check_output(
            ["git", "ls-files"],
            cwd=ROOT,
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
        files = [ROOT / line for line in out.splitlines() if line.strip()]
        if files:
            return [p for p in files if p.is_file()]
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, FileNotFoundError):
        pass

    result: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = [
            d for d in dirnames if d not in {".git", ".lake", "__pycache__"}
        ]
        for fname in filenames:
            result.append(Path(dirpath) / fname)
    return result


def check_repo_hygiene() -> list[str]:
    errors: list[str] = []
    self_rel = Path("scripts/ci_audit.py").as_posix()

    for path in list_tracked_files():
        rel = path.relative_to(ROOT).as_posix()
        name = path.name

        if name.endswith(
            ("-events.jsonl", "-stderr.log", "-last-message.md")
        ) or name.startswith("prompt-"):
            errors.append(f"{rel}: raw telemetry or prompt artifact must not be tracked")
            continue

        if rel == self_rel:
            continue

        if path.suffix in {".lean", ".md", ".py", ".c", ".h", ".toml", ".yml", ".yaml"}:
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError as exc:
                errors.append(f"{rel}: could not read file ({exc})")
                continue
            for match in ABS_PATH_RE.finditer(text):
                lineno = text.count("\n", 0, match.start()) + 1
                errors.append(
                    f"{rel}:{lineno}: local absolute path '{match.group(0)}' found"
                )

    return errors


def check_markdown_links() -> list[str]:
    errors: list[str] = []
    for rel in TOP_LEVEL_DOCS:
        doc_path = ROOT / rel
        if not doc_path.is_file():
            errors.append(f"Missing expected documentation file: {rel}")
            continue
        text = doc_path.read_text(encoding="utf-8")
        # Strip fenced code blocks before scanning links
        stripped = re.sub(r"```[\s\S]*?```", "", text)
        for match in MD_LINK_RE.finditer(stripped):
            target = match.group(1).strip()
            if not target or target.startswith(
                ("#", "http://", "https://", "mailto:")
            ):
                continue
            target_no_frag = target.split("#", 1)[0]
            if not target_no_frag:
                continue
            resolved = (doc_path.parent / target_no_frag).resolve()
            if not resolved.exists():
                lineno = stripped.count("\n", 0, match.start()) + 1
                errors.append(
                    f"{rel}:{lineno}: broken relative link '{target}'"
                )
    return errors


def check_axioms_log(
    log_path: Path, *, require_axioms: bool = False
) -> tuple[list[str], int]:
    errors: list[str] = []
    if not log_path.is_file():
        return [f"Axiom log file not found: {log_path}"], 0

    checked = 0
    for lineno, line in enumerate(
        log_path.read_text(encoding="utf-8", errors="replace").splitlines(), 1
    ):
        m_dep = AXIOM_LINE_RE.search(line)
        if m_dep:
            checked += 1
            decl = m_dep.group(1)
            raw_axioms = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            bad = [a for a in raw_axioms if a not in ALLOWED_AXIOMS]
            if bad:
                errors.append(
                    f"{log_path}:{lineno}: '{decl}' depends on disallowed axiom(s): {bad}"
                )
            continue
        if NO_AXIOM_LINE_RE.search(line):
            checked += 1
            continue
        if "sorryAx" in line or "Lean.ofReduceBool" in line:
            errors.append(f"{log_path}:{lineno}: disallowed axiom marker in build output")

    if require_axioms and checked == 0:
        errors.append(
            f"{log_path}: no '#print axioms' entries found in build log"
        )
    return errors, checked


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit collatz-lean repository invariants.")
    parser.add_argument(
        "--check-axioms",
        type=Path,
        default=None,
        help="Path to a 'lake build' log file to audit '#print axioms' output.",
    )
    parser.add_argument(
        "--require-axioms",
        action="store_true",
        help="Fail if --check-axioms finds zero '#print axioms' entries.",
    )
    parser.add_argument(
        "--check-links",
        action="store_true",
        help="Verify relative Markdown links in top-level documentation files.",
    )
    args = parser.parse_args(argv)

    errors: list[str] = []
    errors.extend(check_frozen_statement())
    lean_errors, lean_count = check_lean_sources()
    errors.extend(lean_errors)
    errors.extend(check_repo_hygiene())

    if args.check_links:
        errors.extend(check_markdown_links())

    axiom_count = 0
    if args.check_axioms is not None:
        ax_errors, axiom_count = check_axioms_log(
            args.check_axioms, require_axioms=args.require_axioms
        )
        errors.extend(ax_errors)

    if errors:
        print(f"CI AUDIT FAILED ({len(errors)} issue(s)):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    summary = (
        f"CI AUDIT PASSED: frozen Statement.lean verified, "
        f"{lean_count} Lean modules clean (0 sorry/admit/native_decide/custom axiom)"
    )
    if args.check_links:
        summary += f", {len(TOP_LEVEL_DOCS)} docs links valid"
    if args.check_axioms is not None:
        summary += f", {axiom_count} '#print axioms' declarations standard-only"
    print(summary)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
