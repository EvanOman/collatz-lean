default:
    @just --list

# Run static Lean, hygiene, and markdown link audit
audit:
    python3 scripts/ci_audit.py --check-links

# Compile-check all Python scripts
py-compile:
    python3 -c "import pathlib, py_compile; [py_compile.compile(str(p), doraise=True) for p in sorted(pathlib.Path('scripts').rglob('*.py'))]"

# Run Ruff on CI audit script
ruff:
    uvx ruff check scripts/ci_audit.py

# Run PyWard semantic/architectural linter (v0.3.0)
pyward:
    uvx --from "git+https://github.com/EvanOman/pyward.git@v0.3.0" pyward check scripts --format agent

lint: audit py-compile ruff pyward

ci: lint
