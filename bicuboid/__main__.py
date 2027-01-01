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
    parser.add_argument(
        "--bound",
        type=int,
        choices=(496, 488),
        default=496,
        help="proven cell bound of the construction, default 496. 488 usually gives thinner cells",
    )
    args = parser.parse_args()
    try:
        if args.verify:
            report = verify_mesh(args.boundary, args.mesh)
        else:
            report = generate(args.boundary, args.mesh, bound=args.bound)
    except (ValueError, RuntimeError, ArithmeticError, OSError, EOFError, zlib.error) as error:
        parser.error(str(error))
    print(json.dumps(asdict(report), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
