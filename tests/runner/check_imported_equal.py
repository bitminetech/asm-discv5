"""Prepare and audit the exact external assembly proof used by a local claim."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

PROFILE = "position-independent-core-imported-call"
SHA256_ARM64 = {
    "repository": "asm-crypto",
    "revision": "6df4597fa0c3584d5eef4f89cbc647797316853d",
    "module": "Proofs.ARM64.NativeEqual",
    "theorem": "Crypto.ARM64.sha256.equal",
    "requirements": "Crypto.ARM64.NativeRequirements.requirements",
    "symbol": "crypto_sha256",
    "abi": "aapcs64",
    "offset": 100,
    "textSHA256": "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744",
}
CALL_OPCODE = bytes.fromhex("00000094")
ARM64_RELOCATIONS = {
    "linux": "R_AARCH64_CALL26",
    "windows": "IMAGE_REL_ARM64_BRANCH26",
    "macos": "ARM64_RELOC_BRANCH26",
}


def imported_call(claim):
    """Accept the reviewed caller, link site and theorem as one binding."""
    specification = claim.get("importedCall")
    if claim["profile"] != PROFILE:
        if specification is not None:
            raise ValueError("an imported call requires its registered native profile")
        return None
    if ((claim["function"], claim["isa"], claim.get("os")) != ("discv5_reseed", "arm64", None)
        or claim.get("localCalls") or claim.get("localData")
        or specification != SHA256_ARM64):
        raise ValueError("the ARM64 Reseed import must match the exact reviewed SHA-256 binding")
    return specification


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def pinned_source(path, trusted, spec):
    if git(path, "rev-parse", "HEAD") != spec["revision"]:
        raise ValueError("imported proof source revision differs from the registered revision")
    if git(path, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("imported proof source must be clean")
    if (path / "lean-toolchain").read_bytes() != (trusted / "lean-toolchain").read_bytes():
        raise ValueError("the imported proof requires the same pinned Lean toolchain")
    wanted = f'fetch {spec["repository"]} {spec["revision"]}'
    recipe = (trusted / "platform/deps.sh").read_text().splitlines()
    if recipe.count(wanted) != 1:
        raise ValueError("native dependency source and imported proof revisions differ")
    submodule = "lean/Imports/arm64"
    expected = git(trusted, "ls-tree", "HEAD", submodule)
    actual = git(path, "ls-tree", "HEAD", submodule)
    if actual != expected or not re.fullmatch(r"160000 commit [0-9a-f]{40}\tlean/Imports/arm64", actual):
        raise ValueError("native proofs do not use the same imported ARM64 semantics")
    for repo in (trusted, path):
        if git(repo / submodule, "rev-parse", "HEAD") != actual.split()[2]:
            raise ValueError("incorrect checkout for the pinned ARM64 semantics")


def exact_artifacts(build, spec, owned, tools, arm64_calls, source):
    """Bind an archive relocation and both linked calls to the verified SHA image."""
    expected_sha = bytes.fromhex((source / "lean/Models/arm64-sha256.text.hex").read_text())
    sha_tools = runpy.run_path(str(source / "tests/runner/check_arm64_artifacts.py"))
    if (hashlib.sha256(expected_sha).hexdigest() != spec["textSHA256"]
        or sha_tools["render_program"](expected_sha) != (source / "lean/Models/ARM64Program.lean").read_text()):
        raise ValueError("SHA-256 model image differs from the registered proof image")
    if len(owned) != 136 or owned[spec["offset"]:spec["offset"] + 4] != CALL_OPCODE:
        raise ValueError("expected a 136-byte ARM64 Reseed image with its archive call placeholder")
    arm64_calls(owned, [spec])

    def file_hash(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    def native_range(path, section, symbol, length):
        names = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
        address = tools["symbol_address"](names, symbol)
        base, data = tools["text_bytes"](path, section)
        offset = address - base
        if not 0 <= offset <= len(data) - length:
            raise ValueError(f"{path}: {symbol} is outside its executable section")
        return address, bytes(data[offset:offset + length])

    results = {}
    fn = "discv5_reseed"
    site = spec["offset"]
    for os_name, relocation in ARM64_RELOCATIONS.items():
        target = f"{os_name}-arm64"
        directory = build / target
        section = "__text" if os_name == "macos" else ".text"
        callee = "_" + spec["symbol"] if os_name == "macos" else spec["symbol"]
        archive = directory / "libasm-discv5.a"
        dependency = directory / "crypto-sha256.o"
        if sha_tools["text_bytes"](dependency.read_bytes()) != expected_sha:
            raise ValueError(f"{dependency}: SHA-256 instructions or constants differ")
        members = subprocess.check_output(["llvm-ar", "t", archive], text=True).splitlines()
        if members.count("discv5.o") != 1:
            raise ValueError(f"{archive}: expected one discv5.o member")
        digest = file_hash(archive)
        with tempfile.TemporaryDirectory(prefix="reseed-image-") as temporary:
            obj = Path(temporary) / "discv5.o"
            obj.write_bytes(subprocess.check_output(["llvm-ar", "p", archive, "discv5.o"]))
            if obj.read_bytes() != (directory / "discv5.o").read_bytes():
                raise ValueError(f"{archive}: loose and archived discv5.o differ")
            caller, body = native_range(obj, section, fn, len(owned))
            relocations = [(at - caller, kind, name)
                           for at, kind, name in tools["text_relocations"](obj, section)
                           if caller <= at < caller + len(owned)]
            undefined = subprocess.check_output(
                ["llvm-nm", "--undefined-only", "--format=just-symbols", obj], text=True).splitlines()
            if body != owned or relocations != [(site, relocation, callee)] or undefined.count(callee) != 1:
                raise ValueError(f"{archive}: archive image or direct SHA-256 relocation differs")
        record = {
            "profile": f"{os_name}-{spec['abi']}-{PROFILE}",
            "loadMapping": "pc = linked symbol address + executable loader slide + byte offset",
            "symbol": fn, "nativeSymbol": fn,
            "archive": {"sha256": digest, "address": hex(caller), "length": len(owned)},
            "importedCall": {
                "dependencyObjectSHA256": file_hash(dependency),
                "textSHA256": spec["textSHA256"],
                "archive": {"instruction": hex(caller + site), "type": relocation, "symbol": callee},
            },
        }
        for kind in ("runner", "node"):
            path = directory / (kind + (".exe" if os_name == "windows" else ""))
            caller, caller_bytes = native_range(path, section, fn, len(owned))
            destination, child_bytes = native_range(path, section, callee, len(expected_sha))
            if caller % 4 or destination % 16 or child_bytes != expected_sha:
                raise ValueError(f"{path}: linked ARM64 entry alignment or SHA-256 image differs")
            if caller_bytes[:site] + CALL_OPCODE + caller_bytes[site + 4:] != owned:
                raise ValueError(f"{path}: linked Reseed instructions differ")
            displacement = arm64_calls(caller_bytes, [spec])[site]
            if caller + displacement != destination:
                raise ValueError(f"{path}: direct call does not land at the verified SHA-256 entry")
            tools["check_linked_mapping"](path, os_name, caller, len(owned))
            tools["check_linked_mapping"](path, os_name, destination, len(expected_sha))
            record[kind] = {"sha256": file_hash(path), "address": hex(caller), "length": len(owned)}
            record["importedCall"][kind] = {
                "instruction": hex(caller + site), "destination": hex(destination),
                "callEncoding": caller_bytes[site:site + 4].hex(),
            }
        results[target] = record
    return results


def check_receipt(target, record, spec):
    """Require the callee identities and relocation in a generated proof receipt."""
    evidence = record.get("importedCall")
    if spec is None:
        if evidence is not None:
            raise ValueError(f"{target}: unregistered imported call")
        return
    os_name = target.removesuffix("-arm64")
    callee = "_" + spec["symbol"] if os_name == "macos" else spec["symbol"]
    if (not isinstance(evidence, dict)
        or set(evidence) != {"archive", "runner", "node", "dependencyObjectSHA256", "textSHA256"}
        or evidence["textSHA256"] != spec["textSHA256"]
        or not re.fullmatch(r"[0-9a-f]{64}", evidence["dependencyObjectSHA256"])
        or evidence["archive"] != {
            "instruction": hex(int(record["archive"]["address"], 16) + spec["offset"]),
            "type": ARM64_RELOCATIONS[os_name],
            "symbol": callee,
        }):
        raise ValueError(f"{target}: incomplete imported call evidence")
    for kind in ("runner", "node"):
        linked = evidence[kind]
        if set(linked) != {"instruction", "destination", "callEncoding"}:
            raise ValueError(f"{target}: incomplete {kind} imported call evidence")
        word = int.from_bytes(bytes.fromhex(linked["callEncoding"]), "little")
        immediate = word & 0x03ffffff
        if immediate & 0x02000000:
            immediate -= 0x04000000
        instruction = int(record[kind]["address"], 16) + spec["offset"]
        if (not re.fullmatch(r"[0-9a-f]{8}", linked["callEncoding"])
            or word >> 26 != 0b100101
            or linked["instruction"] != hex(instruction)
            or linked["destination"] != hex(instruction + 4 * immediate)):
            raise ValueError(f"{target}: wrong {kind} imported call destination")


def check_linked_branches(trusted, work, image, lean, lean_path, docker, claims):
    """Check the six actual linked encodings with the ISA decoder used in Lean."""
    examples = ["import ImportedProofs.Discv5ReseedARM64.Image"]
    for claim in claims:
        spec = imported_call(claim)
        if spec is None:
            continue
        for target, record in sorted(claim["artifacts"].items()):
            check_receipt(target, record, spec)
            for kind in ("runner", "node"):
                linked = record["importedCall"][kind]
                branch = int.from_bytes(bytes.fromhex(linked["callEncoding"]), "little")
                arguments = f'{record[kind]["address"]}#64 {linked["destination"]}#64 {branch:#x}#32'
                examples.append(f"example : Discv5.Reseed.ARM64.CallRelocation {arguments} := ⟨by decide⟩")
    proof = work / "ImportedBranchBindings.lean"
    proof.write_text("\n".join(examples) + "\n")
    command = docker(image, trusted, ((trusted, "ro"), (lean.parent.parent, "ro"), (work, "ro")))
    subprocess.run(command + ["env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
                              str(lean), "-DwarningAsError=true", "--tstack=400000", str(proof)], check=True)
    print("IMPORTED LINKED BRANCHES PASS")


def build_overlay(trusted, claims, lean, lean_path, image, docker, selected_source=None):
    """Join exact checked declaration providers and compile only pinned local sources."""
    spec, = {json.dumps(spec, sort_keys=True)
             for claim in claims if (spec := imported_call(claim)) is not None}
    spec = json.loads(spec)
    root = Path(tempfile.mkdtemp(prefix="imported-equal-", dir=trusted / ".lake"))
    source = root / "source"
    source.mkdir()
    git(source, "init", "-q")
    location = selected_source or f"https://github.com/bitminetech/{spec['repository']}.git"
    git(source, "fetch", "--quiet", "--depth", "1", str(location), spec["revision"])
    git(source, "checkout", "--quiet", "--detach", "FETCH_HEAD")
    git(source, "submodule", "update", "--init", "--depth", "1", "lean/Imports/arm64")
    pinned_source(source, trusted, spec)

    subprocess.run(["lake", "build", f"+{spec['module']}:olean"], cwd=source, check=True)
    upstream_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                            cwd=source, text=True).strip()
    mixed = root / "mixed"
    local_objects = trusted / ".lake/build/lib/lean"
    imported_objects = source / ".lake/build/lib/lean"
    allowed_overlap = {"Proofs.Baseline", "EthLib.Base.Bytes"}
    for artifact in sorted(imported_objects.rglob("*.olean")):
        relative = artifact.relative_to(imported_objects)
        if (local_objects / relative).is_file():
            module = ".".join(relative.with_suffix("").parts)
            if module not in allowed_overlap and not module.startswith("Arm64."):
                raise ValueError(f"overlapping module providers for {module}")
    shutil.copytree(local_objects, mixed)
    shutil.copytree(imported_objects, mixed, dirs_exist_ok=True)

    # Crypto uses a compatible superset of the Bytes declarations. Both original
    # source providers are checked against the resulting environment below.
    local = (trusted / "lean/Proofs/Baseline.lean").read_text()
    if not local.startswith("import Init\n"):
        raise ValueError("unexpected local baseline import header")
    baseline = (source / "lean/Proofs/Baseline.lean").read_text()
    generated = mixed / "Proofs/Baseline.lean"
    generated.write_text(baseline + "\n" + local.removeprefix("import Init\n"))
    for companion in generated.parent.glob("Baseline.olean.*"):
        companion.unlink()

    toolchain = lean.parent.parent
    combined_path = f"{mixed}:{lean_path}:{upstream_path}"
    command = docker(image, mixed, ((trusted, "ro"), (toolchain, "ro"), (mixed, "rw")))
    command += ["env", f"LEAN_PATH={combined_path}", f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]
    flags = ["-DwarningAsError=true", "--tstack=400000"]
    subprocess.run(command + flags + ["-R", str(mixed), "-o", str(generated.with_suffix(".olean")),
                                      str(generated)], check=True)
    built = set()
    parser = trusted / "tests/runner/lean/EqualImports.lean"

    def build_local(module):
        if module in built:
            return
        if not re.fullmatch(r"(?:ImportedProofs|Requirements)\.[A-Za-z0-9_.]+", module):
            raise ValueError(f"unsupported local imported-proof module {module}")
        relative = Path(*module.split(".")).with_suffix(".lean")
        module_source = trusted / "lean" / relative
        dependencies = subprocess.check_output([str(lean), "--run", str(parser), str(module_source)],
                                               cwd=trusted, text=True).splitlines()
        for imported in dependencies:
            if imported.startswith(("ImportedProofs.", "Requirements.")):
                build_local(imported)
        output = (mixed / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(command + flags + ["-R", str(trusted / "lean"), "-o", str(output),
                                          str(module_source)], check=True)
        built.add(module)

    for claim in claims:
        if imported_call(claim) is not None:
            build_local(claim["expectedModule"])
            for support in claim.get("supportModules", []):
                build_local(support)

    check = trusted / "tests/runner/lean/CheckImportedOverlay.lean"
    expected_modules = sorted(claim["expectedModule"] for claim in claims if imported_call(claim))
    subprocess.run(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                      spec["module"], spec["theorem"], spec["requirements"],
                                      *expected_modules], check=True)
    return source, combined_path
