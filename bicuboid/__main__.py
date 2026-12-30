"""Mesh a convex bicuboid or check an existing exact mesh."""

import argparse
import json
import zlib
from dataclasses import asdict
from pathlib import Path

from .api import generate, verify_mesh


def main() -> None:
    parser = argparse.ArgumentParser(prog="bicuboid", description=__doc__)
    parser.add_argument(
        "boundary", type=Path, help="JSON with 12 rational points and optional faces"
    )
    parser.add_argument(
        "mesh", type=Path, help="new .hex.gz filename, or existing mesh with --verify"
    )
    parser.add_argument(
        "--verify", action="store_true", help="check an existing mesh without writing it"
    )
    args = parser.parse_args()
    try:
        action = verify_mesh if args.verify else generate
        report = action(args.boundary, args.mesh)
    except (ValueError, RuntimeError, ArithmeticError, OSError, EOFError, zlib.error) as error:
        parser.error(str(error))
    print(json.dumps(asdict(report), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
