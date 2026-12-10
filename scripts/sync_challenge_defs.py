#!/usr/bin/env python3
"""Copy the shared Solution definitions to the Challenge, or check the copy."""

import argparse
from pathlib import Path

PALOMAR = Path(__file__).resolve().parents[1] / "Palomar"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def block(text: str, path: Path) -> tuple[int, int]:
    start, end = text.find(BEGIN), text.find(END)
    if start < 0 or end < start or text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit(f"{path.name} must contain one pair of shared definition markers")
    return start, end + len(END)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify that the copy matches")
    args = parser.parse_args()

    solution_path = PALOMAR / "Solution.lean"
    challenge_path = PALOMAR / "Challenge.lean"
    solution = solution_path.read_text(encoding="utf-8")
    challenge = challenge_path.read_text(encoding="utf-8")
    start, end = block(solution, solution_path)
    shared = solution[start:end]
    start, end = block(challenge, challenge_path)
    if challenge[start:end] == shared:
        print("Challenge definitions match the Solution.")
    elif args.check:
        raise SystemExit("Run python3 scripts/sync_challenge_defs.py to synchronize the Challenge")
    else:
        challenge_path.write_text(challenge[:start] + shared + challenge[end:], encoding="utf-8")


if __name__ == "__main__":
    main()
