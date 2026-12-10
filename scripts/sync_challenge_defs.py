#!/usr/bin/env python3
"""Copy the shared definitions to the Challenge, or check the copies."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "Palomar"
SOURCES = (
    ("SHARED DEFINITIONS", PALOMAR / "Solution.lean"),
    ("GENERATOR DEFINITIONS", ROOT / "Lollipop" / "GeneratorDefs.lean"),
)


def block(text: str, path: Path, label: str) -> tuple[int, int]:
    begin, finish = f"-- BEGIN {label}\n", f"-- END {label}\n"
    start, end = text.find(begin), text.find(finish)
    if start < 0 or end < start or text.count(begin) != 1 or text.count(finish) != 1:
        raise SystemExit(f"{path.name} must contain one pair of {label.lower()} markers")
    return start, end + len(finish)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify that the copy matches")
    args = parser.parse_args()

    challenge_path = PALOMAR / "Challenge.lean"
    challenge = challenge_path.read_text(encoding="utf-8")
    updated = challenge
    for label, source_path in SOURCES:
        source = source_path.read_text(encoding="utf-8")
        start, end = block(source, source_path, label)
        shared = source[start:end]
        start, end = block(updated, challenge_path, label)
        if args.check and updated[start:end] != shared:
            raise SystemExit(f"{label.title()} differ. Run python3 scripts/sync_challenge_defs.py")
        updated = updated[:start] + shared + updated[end:]
    if updated != challenge:
        challenge_path.write_text(updated, encoding="utf-8")
    else:
        print("Challenge definitions match their sources.")


if __name__ == "__main__":
    main()
