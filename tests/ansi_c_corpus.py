"""Run the archived C fixtures using the certified Lean parser."""
import argparse
from collections import defaultdict
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("poc", type=Path, help="Extensible-PEG_PoC/test/C directory")
    parser.add_argument("lean_c", type=Path, nargs="?", help="C-parsing-for-Lean4/Tests directory")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    by_entry = defaultdict(list)
    by_directory = {}
    fixtures = sorted(args.poc.rglob("*.c"))
    if not fixtures:
        parser.error(f"no C fixtures under {args.poc}")
    for path in fixtures:
        entry, _ = path.stem.rsplit("_", 1)
        if by_directory.setdefault(path.parent.name, entry) != entry:
            parser.error(f"ambiguous production for {path.parent}")
        by_entry[entry].append(path.resolve())

    if args.lean_c:
        others = sorted(args.lean_c.rglob("*.c"))
        if not others:
            parser.error(f"no C fixtures under {args.lean_c}")
        # This archive abbreviates filenames, but uses the same production
        # directories as the PoC. SQLite has its own directory here.
        for path in others:
            folder = path.parent.name
            entry = "translation_unit" if folder == "SQLite" else by_directory[folder]
            by_entry[entry].append(path.resolve())

    subprocess.run(["lake", "build", "ansiC"], cwd=root, check=True)
    for entry, paths in sorted(by_entry.items()):
        subprocess.run([root / ".lake/build/bin/ansiC", entry, *paths], check=True)
    print(f"Passed all {sum(map(len, by_entry.values()))} whole-input fixtures.")


if __name__ == "__main__":
    main()
