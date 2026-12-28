"""Verify all hosted equality fragments and emit the standard coverage receipt."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile
from functools import cache


CHECK = runpy.run_path(str(Path(__file__).with_name("check_equal.py")))
SCOPES = CHECK["EQUAL_SCOPES"]
claim_key = CHECK["claim_key"]


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate equality receipt field {key}")
        result[key] = value
    return result


@cache
def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or redirected equality evidence {path}")
    with path.open("rb") as evidence:
        return hashlib.file_digest(evidence, "sha256").hexdigest()


def check_record(claim, approved, build):
    expected = {**approved, "proof": "equal", "theorem": CHECK["theorem_name"](approved)}
    if {k: v for k, v in claim.items() if k != "artifacts"} != expected:
        raise ValueError(f"equality registry drift at {claim_key(claim)}")
    artifacts = claim["artifacts"]
    isa = approved["isa"]
    systems = CHECK["claim_systems"](approved)
    if set(artifacts) != {f"{system}-{isa}" for system in systems}:
        raise ValueError(f"wrong artifact set for {claim_key(claim)}")
    for system in systems:
        target = f"{system}-{isa}"
        record = artifacts[target]
        directory = build / target
        suffix = ".exe" if system == "windows" else ""
        for kind, name in (("archive", "libasm-discv5.a"), ("node", "node" + suffix),
                           ("runner", "runner" + suffix)):
            path = directory / name
            recorded = record.get("runnerAbsent") if kind == "runner" and kind not in record else record[kind]["sha256"]
            if recorded != digest(path):
                raise ValueError(f"equality receipt disagrees with built artifact {path}")


def merge(registered, fragments, build, metadata):
    directories = {f"equal-fragment-{scope}" for scope in SCOPES}
    if {path.name for path in fragments.iterdir()} != directories:
        raise ValueError("equality fragments are missing or unexpected")
    owned = {}
    corroborated = {}
    for scope in SCOPES:
        directory = fragments / f"equal-fragment-{scope}"
        if directory.is_symlink() or {path.name for path in directory.iterdir()} != {"fragment.json"}:
            raise ValueError(f"incomplete equality fragment {scope}")
        path = directory / "fragment.json"
        if path.is_symlink():
            raise ValueError(f"redirected equality fragment {scope}")
        fragment = json.loads(path.read_text(), object_pairs_hook=reject_duplicate_keys)
        fragment_attempt = fragment.get("ciAttempt")
        run_attempt = metadata.get("ciAttempt")
        if (not isinstance(fragment_attempt, str) or not fragment_attempt.isdigit()
                or not isinstance(run_attempt, str) or not run_attempt.isdigit()
                or not (1 <= int(fragment_attempt) <= int(run_attempt))):
            raise ValueError(f"mismatched equality metadata in {scope}")
        if {k: v for k, v in fragment.items() if k not in {"checked", "corroborated", "ciAttempt"}} != {
            **{k: v for k, v in metadata.items() if k != "ciAttempt"}, "scope": scope,
        }:
            raise ValueError(f"mismatched equality metadata in {scope}")
        own = {claim_key(claim): claim for claim in CHECK["owned_claims"](registered, scope)}
        support = {claim_key(claim): claim for claim in CHECK["scoped_claims"](registered, scope)
                   if claim_key(claim) not in own}
        for label, expected, output in (("checked", own, owned), ("corroborated", support, corroborated)):
            seen = set()
            for row in fragment[label]:
                key = claim_key(row)
                if key not in expected or key in seen:
                    raise ValueError(f"unexpected or duplicate {label} claim {key} in {scope}")
                check_record(row, expected[key], build)
                seen.add(key)
                if label == "checked" and key in output:
                    raise ValueError(f"claim {key} has more than one owner")
                if key in output and output[key] != row:
                    raise ValueError(f"conflicting equality evidence for {key}")
                output[key] = row
            if seen != expected.keys():
                raise ValueError(f"missing {label} claims in {scope}")
    if owned.keys() != {claim_key(claim) for claim in registered}:
        raise ValueError("equality fragments do not cover the pinned registry")
    for key, row in corroborated.items():
        if owned.get(key) != row:
            raise ValueError(f"corroborating evidence disagrees with the owner of {key}")
    return {**metadata, "checked": [owned[claim_key(claim)] for claim in registered]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("candidate", "trusted", "fragments", "build", "output"):
        parser.add_argument("--" + key, type=lambda value: Path(value).resolve(), required=True)
    for key in ("revision", "commit", "verifier-image"):
        parser.add_argument("--" + key, required=True)
    args = parser.parse_args()
    registered = CHECK["read_claims"](args.trusted)
    CHECK["check_context"](args, registered)
    if not registered or not re.fullmatch(r"sha256:[0-9a-f]{64}", args.verifier_image):
        raise ValueError("missing pinned equality claims or verifier image")
    metadata = {
        "candidate": args.commit, "expectedCommit": args.revision,
        "toolchain": CHECK["TOOLCHAIN"], "ciRun": os.environ["GITHUB_RUN_ID"],
        "ciAttempt": os.environ["GITHUB_RUN_ATTEMPT"], "permittedAxioms": CHECK["AXIOMS"],
        "verifierImage": args.verifier_image, "workflowSHA256": digest(args.trusted / CHECK["WORKFLOW"]),
    }
    receipt = merge(registered, args.fragments, args.build, metadata)
    ticks = runpy.run_path(str(args.trusted / "tests/runner/tick_tables.py"))
    os.chdir(args.candidate)
    roles = {name: role for _, functions in ticks["documented"]() for name, role in functions}
    with tempfile.NamedTemporaryFile("w", dir=args.output.parent, prefix=".equal-receipt-") as output:
        output.write(json.dumps(receipt, indent=2) + "\n")
        output.flush()
        ticks["checked_proofs"](Path(output.name), roles)
        args.output.write_bytes(Path(output.name).read_bytes())
    print(f"Combined {len(receipt['checked'])} unique checked equality claims")


if __name__ == "__main__":
    main()
