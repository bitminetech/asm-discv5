"""Prepare and audit the exact external assembly proof used by a local claim."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import filecmp
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import threading

_BATCH_THREADS = threading.local()


def _batch_threads():
    return getattr(_BATCH_THREADS, "count", 1)

PROFILE = "position-independent-core-imported-call"
SHA256_ARM64 = {
    "repository": "asm-crypto",
    "revision": "8d5954e13d12a42427acdfe4004679ca1c569168",
    "module": "Proofs.ARM64.NativeEqual",
    "theorem": "Crypto.ARM64.sha256.equal",
    "requirements": "Crypto.ARM64.NativeRequirements.requirements",
    "symbol": "crypto_sha256",
    "abi": "aapcs64",
    "offset": 100,
    "textSHA256": "8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744",
}
RESEED_X86 = runpy.run_path(str(Path(__file__).with_name("check_reseed_x86_equal.py")))
SHA256_X86 = RESEED_X86["SHA256_X86"]
RANDOM_X86 = {**SHA256_X86, "offset": 130}
RESEED_RISCV64 = runpy.run_path(str(Path(__file__).with_name("check_reseed_riscv64_equal.py")))
SHA256_RISCV64 = RESEED_RISCV64["SHA256_RISCV64"]
RANDOM_RV_HELPERS = runpy.run_path(str(Path(__file__).with_name("check_random_riscv64_equal.py")))
RANDOM_RISCV64 = RANDOM_RV_HELPERS["SHA256"]
HASH = runpy.run_path(str(Path(__file__).with_name("check_hash_import.py")))
HASH_X86_HELPERS = runpy.run_path(str(Path(__file__).with_name("check_hash_x86_equal.py")))
HASH_X86 = HASH_X86_HELPERS["HASH_X86"]
HASH_RV_HELPERS = runpy.run_path(str(Path(__file__).with_name("check_hash_riscv64_equal.py")))
HASH_RISCV64 = HASH_RV_HELPERS["HASH_RISCV64"]
HASH_ARM64 = {"sha256": {**SHA256_ARM64, "offset": 88}, "keccak256": HASH["KECCAK_ARM64"]}
RANDOM_ARM64 = {**SHA256_ARM64, "offset": 112}
RANDOM_ARM64_COPY = {"function": "discv5_copy", "offset": 140}
RANDOM_ARM64_EXTENT = 184


MESSAGE_DECRYPT = runpy.run_path(str(Path(__file__).with_name("check_message_decrypt_arm64.py")))
GCM_ARM64 = MESSAGE_DECRYPT["GCM_ARM64"]
SEND_WHOAREYOU = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_arm64_images.py")))
CTR_ARM64 = SEND_WHOAREYOU["CTR_ARM64"]
PACKET_DECODE = runpy.run_path(str(Path(__file__).with_name("check_packet_decode_arm64_images.py")))
CTR_PACKET_ARM64 = PACKET_DECODE["CTR_PACKET_ARM64"]
SEND_WHOAREYOU_X86 = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_x86_images.py")))
CTR_X86 = SEND_WHOAREYOU_X86["CTR_X86"]
PACKET_DECODE_X86 = runpy.run_path(str(Path(__file__).with_name("check_packet_decode_x86_images.py")))
CTR_PACKET_X86 = PACKET_DECODE_X86["CTR_PACKET_X86"]
MESSAGE_DECRYPT_X86 = runpy.run_path(str(Path(__file__).with_name("check_message_decrypt_x86.py")))
GCM_X86 = MESSAGE_DECRYPT_X86["GCM_X86"]
MESSAGE_DECRYPT_RISCV64 = runpy.run_path(str(Path(__file__).with_name("check_message_decrypt_riscv64.py")))
GCM_RISCV64 = MESSAGE_DECRYPT_RISCV64["GCM_RISCV64"]
SEND_WHOAREYOU_RISCV64 = runpy.run_path(str(Path(__file__).with_name("check_send_whoareyou_riscv64_images.py")))
CTR_RISCV64 = SEND_WHOAREYOU_RISCV64["CTR_RISCV64"]
PACKET_DECODE_RISCV64 = runpy.run_path(str(Path(__file__).with_name("check_packet_decode_riscv64_images.py")))
CTR_PACKET_RISCV64 = PACKET_DECODE_RISCV64["CTR_PACKET_RISCV64"]
RV_CTR = (CTR_RISCV64, CTR_PACKET_RISCV64)
PACKET_ENCODE = runpy.run_path(str(Path(__file__).with_name("check_packet_encode_images.py")))
ENCODE = PACKET_ENCODE["SPEC"]
DERIVE_CHECK = runpy.run_path(str(Path(__file__).with_name("check_derive_keys.py")))
DERIVE = {isa: DERIVE_CHECK["registration"](isa)["importedCall"] for isa in DERIVE_CHECK["SITES"]}
ID_VERIFY_ARM64_CHECK = runpy.run_path(str(Path(__file__).with_name("check_id_verify_arm64.py")))
VERIFY_ARM64 = ID_VERIFY_ARM64_CHECK["VERIFY_ARM64"]
ID_VERIFY_NONARM = runpy.run_path(str(Path(__file__).with_name("check_id_verify_nonarm.py")))
VERIFY = {"arm64": VERIFY_ARM64, **ID_VERIFY_NONARM["VERIFY"]}
SIGN_CHECK = runpy.run_path(str(Path(__file__).with_name("check_signing_images.py")))
SIGN = {isa: SIGN_CHECK["registration"](isa)["importedCall"] for isa in SIGN_CHECK["SITES"]}
RECORD = {isa: SIGN_CHECK["record_registration"](isa)["importedCall"] for isa in SIGN_CHECK["SITES"]}
INIT = {isa: SIGN_CHECK["init_registration"](isa)["importedCall"] for isa in SIGN_CHECK["SITES"]}
WHO = {isa: SIGN_CHECK["who_registration"](isa)["importedCall"] for isa in SIGN_CHECK["SITES"]}
SIGNING = (*SIGN.values(), *RECORD.values(), *INIT.values(), *WHO.values())


ENR_CHECK = runpy.run_path(str(Path(__file__).with_name("check_enr_decode_arm64_image.py")))
ENR_ARM64 = ENR_CHECK["SPEC"]
ENR_X86_CHECK = runpy.run_path(str(Path(__file__).with_name("check_enr_decode_x86_image.py")))
ENR_X86 = ENR_X86_CHECK["SPEC"]
ENR_RV_CHECK = runpy.run_path(str(Path(__file__).with_name("check_enr_decode_riscv64_image.py")))
ENR_RV = ENR_RV_CHECK["SPEC"]
ENR = {"arm64": ENR_ARM64, "x86_64": ENR_X86, "riscv64": ENR_RV}
DISPATCH = runpy.run_path(str(Path(__file__).with_name("check_handle_message_images.py")))
HANDLE = {isa: DISPATCH["specification"](isa, enr) for isa, enr in ENR.items()}
ENR_SUPPORT = {"arm64": "ImportedProofs.Discv5ENRDecode.ARM64ProjectedRun",
               "x86_64": "ImportedProofs.Discv5ENRDecode.X86PairedRun",
               "riscv64": "ImportedProofs.Discv5ENRDecode.RISCV64.AdmissionPair"}


def identity_import(spec):
    return spec in SIGNING or spec in VERIFY.values() or spec in ENR.values() or spec in DERIVE.values()



def ctr_import(spec):
    return spec in (CTR_ARM64, CTR_PACKET_ARM64, CTR_X86, CTR_PACKET_X86)


def ctr_helper(spec):
    if spec == CTR_PACKET_ARM64:
        return PACKET_DECODE
    if spec == CTR_PACKET_X86:
        return PACKET_DECODE_X86
    return SEND_WHOAREYOU if spec == CTR_ARM64 else SEND_WHOAREYOU_X86


def gcm_import(spec):
    return spec in (GCM_ARM64, GCM_X86)


def rv_ctr_helper(spec):
    if spec == CTR_RISCV64:
        return SEND_WHOAREYOU_RISCV64
    if spec == CTR_PACKET_RISCV64:
        return PACKET_DECODE_RISCV64
    raise ValueError("unregistered RV64 CTR caller")


def riscv_import(spec):
    return spec in (SHA256_RISCV64, HASH_RISCV64, RANDOM_RISCV64, GCM_RISCV64, *RV_CTR)


def import_leaves(spec):
    if spec in HANDLE.values() or spec in DERIVE.values() or spec in INIT.values() or spec in WHO.values():
        return spec["calls"]
    if spec in ENCODE.values():
        return spec["imports"]
    if spec == ENR_RV:
        return ENR_RV_CHECK["IMPORTS"]
    if spec == ENR_X86:
        return ENR_X86_CHECK["IMPORTS"]
    if spec == ENR_ARM64:
        return ENR_CHECK["IMPORTS"]
    if spec in (HASH_ARM64, HASH_X86, HASH_RISCV64):
        return [spec["sha256"], spec["keccak256"]]
    return [spec]


CALL_OPCODE = bytes.fromhex("00000094")
ARM64_RELOCATIONS = {
    "linux": "R_AARCH64_CALL26",
    "windows": "IMAGE_REL_ARM64_BRANCH26",
    "macos": "ARM64_RELOC_BRANCH26",
}


def imported_call(claim):
    """Accept the reviewed caller, link site and theorem as one binding."""
    specification = claim.get("importedCall")
    if claim["function"] in SIGN_CHECK["DIRECT_NODES"]:
        isa = claim["isa"]
        if (isa not in SIGN or "os" in claim or "importedCall" in claim or claim.get("localData")
                or claim.get("supportModules") or "macosSymbol" in claim or
                any(claim.get(k) != v for k, v in SIGN_CHECK["node_registration"](isa, claim["function"]).items())):
            raise ValueError(f"{claim['function']} requires all local calls and the exact reviewed profile")
        return None
    if claim["function"] == SIGN_CHECK["CHANGE"]:
        isa = claim["isa"]
        if (isa not in SIGN or "os" in claim or "importedCall" in claim or claim.get("localData")
                or claim.get("supportModules") or
                any(claim.get(k) != v for k, v in SIGN_CHECK["change_registration"](isa).items())):
            raise ValueError("RecordChange requires all six local calls and the exact reviewed profile")
        return None
    if claim["function"] in (SIGN_CHECK["NAME"], SIGN_CHECK["RECORD"], SIGN_CHECK["INIT"], SIGN_CHECK["WHO"]):
        isa = claim["isa"]
        if (isa not in SIGN or "os" in claim or claim.get("localData") or claim.get("supportModules")
                or any(claim.get(k) != v for k, v in SIGN_CHECK["signing_claim"](isa, claim["function"]).items())):
            raise ValueError("signing requires the exact local calls and pinned signing bridge")
        return specification
    if claim["function"] == DERIVE_CHECK["NAME"]:
        isa = claim["isa"]
        if (isa not in DERIVE or "os" in claim or claim.get("localData") or claim.get("supportModules")
                or any(claim.get(k) != v for k, v in DERIVE_CHECK["registration"](isa).items())):
            raise ValueError("DeriveKeys requires all Copy, ECDH and HKDF bindings")
        return specification
    if claim["function"] == DISPATCH["NAME"]:
        isa = claim["isa"]
        if (isa not in HANDLE or specification != HANDLE[isa] or claim["profile"] != PROFILE or
                claim.get("os") is not None or claim.get("entryAlignment") != (1 if isa == "x86_64" else 4) or
                claim.get("executableExtent") != DISPATCH["EXTENTS"][isa] or claim.get("localData") or
                claim.get("localCalls") != DISPATCH["local_calls"](isa)):
            raise ValueError("HandleMessage requires the exact decoder, copy, field and handler sites")
        return specification
    if claim["function"] == "discv5_packet_encode":
        isa = claim["isa"]
        arch = isa.upper()
        if (isa not in ENCODE or specification != ENCODE[isa] or claim["profile"] != PROFILE or
            claim.get("os") is not None or claim.get("entryAlignment") != (1 if isa == "x86_64" else 4) or
            claim.get("executableExtent") != PACKET_ENCODE["EXTENTS"][isa] or
            claim.get("localCalls") != PACKET_ENCODE["LOCAL_CALLS"][isa] or
            claim.get("localData") != PACKET_ENCODE["data_binding"](isa) or
            claim.get("supportModules") != [f"ImportedProofs.Discv5PacketEncode.{arch}RunEnd"] or
            claim.get("expectedModule") != f"Requirements.Discv5PacketEncode{arch}" or
            claim.get("requirements") != f"Discv5.PacketEncode.{arch}.requirements" or
            claim.get("proofModule") != f"Equal.Discv5PacketEncode{arch}"):
            raise ValueError("PacketEncode requires the exact two AES and thirteen local calls")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_enr_decode", "x86_64", None):
        if (claim["profile"] != PROFILE or claim.get("localCalls") != ENR_X86_CHECK["LOCAL_CALLS"]
            or claim.get("localData") or specification != ENR_X86 or claim.get("entryAlignment") != 1
            or claim.get("executableExtent") != ENR_X86_CHECK["EXTENT"]):
            raise ValueError("x86-64 ENR requires the exact local, RLP, decompression and verification calls")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_enr_decode", "riscv64", None):
        if (claim["profile"] != PROFILE or claim.get("localCalls") != ENR_RV_CHECK["LOCAL_CALLS"]
            or claim.get("localData") or specification != ENR_RV or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != ENR_RV_CHECK["EXTENT"]):
            raise ValueError("RISC-V ENR requires the exact local, RLP, decompression and verification calls")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_enr_decode", "arm64", None):
        if (claim["profile"] != PROFILE or claim.get("localCalls") != ENR_CHECK["LOCAL_CALLS"]
            or claim.get("localData") or specification != ENR_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != ENR_CHECK["EXTENT"]):
            raise ValueError("ARM64 ENR requires the exact local, RLP, decompression and verification calls")
        return specification
    if claim["profile"] != PROFILE:
        if specification is not None:
            raise ValueError("an imported call requires its registered native profile")
        return None
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_hash", "x86_64", None):
        if (claim.get("localCalls") or claim.get("localData") or specification != HASH_X86
            or claim.get("executableExtent") != 99):
            raise ValueError("the x86-64 Hash claim must match the exact two digest bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_random", "x86_64", None):
        if (claim.get("localCalls") or claim.get("localData") or specification != RANDOM_X86
            or claim.get("entryAlignment") != 1 or claim.get("executableExtent") != 183):
            raise ValueError("x86-64 Random requires its exact SHA-256 call and image extent")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_reseed", "x86_64", None):
        if (claim.get("localCalls") or claim.get("localData") or specification != SHA256_X86
            or claim.get("executableExtent") != 147):
            raise ValueError("the x86-64 Reseed import must match the exact reviewed SHA-256 binding")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_hash", "riscv64", None):
        if (claim.get("localCalls") != [HASH_RV_HELPERS["COPY_CALL"]] or claim.get("localData")
            or specification != HASH_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != HASH_RV_HELPERS["FETCH_BOUND"]):
            raise ValueError("RISC-V Hash requires its exact reviewed Copy, SHA-256, and Keccak bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_random", "riscv64", None):
        if (claim.get("localCalls") != [RANDOM_RV_HELPERS["COPY_CALL"]] or claim.get("localData")
            or specification != RANDOM_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != RANDOM_RV_HELPERS["FETCH_EXTENT"]):
            raise ValueError("RISC-V Random requires its exact reviewed Copy and SHA-256 bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_reseed", "riscv64", None):
        if (claim.get("localCalls") != [RESEED_RISCV64["COPY_CALL"]] or claim.get("localData")
            or specification != SHA256_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != 120):
            raise ValueError("RISC-V Reseed requires its exact reviewed Copy and SHA-256 bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_send_whoareyou", "arm64", None):
        if (claim.get("localCalls") != SEND_WHOAREYOU["LOCAL_CALLS"] or claim.get("localData")
            or specification != CTR_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != 228):
            raise ValueError("ARM64 WHOAREYOU requires its exact Copy, SendPacket, and AES CTR bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_packet_decode", "arm64", None):
        if (claim.get("localCalls") != PACKET_DECODE["LOCAL_CALLS"]
            or claim.get("localData") != PACKET_DECODE["LOCAL_DATA"]
            or specification != CTR_PACKET_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != PACKET_DECODE["EXTENT"]):
            raise ValueError("ARM64 packet decoder requires its exact Copy, LoadBE, AES CTR, and protocol bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_packet_decode", "x86_64", None):
        if (claim.get("localCalls") != PACKET_DECODE_X86["LOCAL_CALLS"]
            or claim.get("localData") != PACKET_DECODE_X86["LOCAL_DATA"]
            or specification != CTR_PACKET_X86 or claim.get("entryAlignment") != 1
            or claim.get("executableExtent") != PACKET_DECODE_X86["EXTENT"]):
            raise ValueError("x86-64 packet decoder requires its exact Copy, LoadBE, AES CTR, and protocol bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_send_whoareyou", "x86_64", None):
        if (claim.get("localCalls") != SEND_WHOAREYOU_X86["LOCAL_CALLS"] or claim.get("localData")
            or specification != CTR_X86 or claim.get("entryAlignment") != 1
            or claim.get("executableExtent") != SEND_WHOAREYOU_X86["EXTENT"]):
            raise ValueError("x86-64 WHOAREYOU requires its exact Copy, SendPacket, and AES CTR bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_packet_decode", "riscv64", None):
        if (claim.get("localCalls") != PACKET_DECODE_RISCV64["LOCAL_CALLS"]
            or claim.get("localData") != PACKET_DECODE_RISCV64["LOCAL_DATA"]
            or specification != CTR_PACKET_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != PACKET_DECODE_RISCV64["LINKED_EXTENT"]):
            raise ValueError("RISC-V PacketDecode requires its Copy, LoadBE, AES-CTR and protocol bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_send_whoareyou", "riscv64", None):
        if (claim.get("localCalls") != SEND_WHOAREYOU_RISCV64["LOCAL_CALLS"] or claim.get("localData")
            or specification != CTR_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != SEND_WHOAREYOU_RISCV64["LINKED_EXTENT"]):
            raise ValueError("RISC-V WHOAREYOU requires exact Copy, SendPacket and AES-CTR bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_message_decrypt", "riscv64", None):
        if (claim.get("localCalls") != [MESSAGE_DECRYPT_RISCV64["COPY_CALL"]] or claim.get("localData")
            or specification != GCM_RISCV64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != MESSAGE_DECRYPT_RISCV64["LINKED_EXTENT"]):
            raise ValueError("RISC-V message decryption requires exact Linux User Copy and AES-GCM OPEN bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_message_decrypt", "x86_64", None):
        if (claim.get("localCalls") != [MESSAGE_DECRYPT_X86["COPY_CALL"]] or claim.get("localData")
            or specification != GCM_X86 or claim.get("entryAlignment") != 1
            or claim.get("executableExtent") != MESSAGE_DECRYPT_X86["EXTENT"]):
            raise ValueError("x86-64 message decryption requires the exact Copy and AES-GCM OPEN bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_message_decrypt", "arm64", None):
        if (claim.get("localCalls") != [MESSAGE_DECRYPT["COPY_CALL"]] or claim.get("localData")
            or specification != GCM_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != 200):
            raise ValueError("ARM64 message decryption requires the exact Copy and AES-GCM OPEN bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_id_verify", "arm64", None):
        if (claim.get("localCalls") != ID_VERIFY_ARM64_CHECK["LOCAL_CALLS"] or claim.get("localData")
            or specification != VERIFY_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != 188):
            raise ValueError("ARM64 identity verification requires the four Copy sites, Hash and exact Verify")
        return specification
    if claim["function"] == "discv5_id_verify" and claim["isa"] in ID_VERIFY_NONARM["VERIFY"] and "os" not in claim:
        isa = claim["isa"]
        if (claim.get("localCalls") != ID_VERIFY_NONARM["local_calls"](isa) or claim.get("localData")
            or specification != VERIFY[isa] or claim.get("entryAlignment") != ID_VERIFY_NONARM["ALIGNMENT"][isa]
            or claim.get("executableExtent") != ID_VERIFY_NONARM["EXTENT"][isa]):
            raise ValueError(f"{isa} identity verification requires its exact Copy, Hash and Verify bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_hash", "arm64", None):
        if (claim.get("localCalls") != [HASH["COPY_CALL"]] or claim.get("localData")
            or specification != HASH_ARM64):
            raise ValueError("the ARM64 Hash claim must match the exact two digest bindings")
        return specification
    if (claim["function"], claim["isa"], claim.get("os")) == ("discv5_random", "arm64", None):
        if (claim.get("localCalls") != [RANDOM_ARM64_COPY] or claim.get("localData")
            or specification != RANDOM_ARM64 or claim.get("entryAlignment") != 4
            or claim.get("executableExtent") != RANDOM_ARM64_EXTENT):
            raise ValueError("ARM64 Random requires its exact Copy and SHA-256 bindings")
        return specification
    if ((claim["function"], claim["isa"], claim.get("os")) != ("discv5_reseed", "arm64", None)
        or claim.get("localCalls") or claim.get("localData")
        or specification != SHA256_ARM64):
        raise ValueError("the ARM64 Reseed import must match the exact reviewed SHA-256 binding")
    return specification


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args], text=True).strip()


def pinned_source(path, trusted, spec, native_pin=None, keccak_isas=()):
    if git(path, "rev-parse", "HEAD") != spec["revision"]:
        raise ValueError("imported proof source revision differs from the registered revision")
    if git(path, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("imported proof source must be clean")
    if (path / "lean-toolchain").read_bytes() != (trusted / "lean-toolchain").read_bytes():
        raise ValueError("the imported proof requires the same pinned Lean toolchain")
    native_revision = spec["revision"] if native_pin is None else SHA256_ARM64["revision"]
    wanted = f'fetch {spec["repository"]} {native_revision}'
    recipe = (trusted / "platform/deps.sh").read_text().splitlines()
    if recipe.count(wanted) != 1:
        raise ValueError("native dependency source and imported proof revisions differ")
    if native_pin is not None:
        for isa in keccak_isas:
            native = f"asm/core/{isa}/keccak.s"
            if git(path, "rev-parse", f"HEAD:{native}") != git(native_pin, "rev-parse", f"HEAD:{native}"):
                raise ValueError(f"{isa}: Keccak-256 proof and native pins do not have identical assembly")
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
    sha_tools = runpy.run_path(str(source / "tests/runner/check_arm64_artifacts.py"))
    expected_sha = sha_tools["model_image"](source)
    if (hashlib.sha256(expected_sha).hexdigest() != spec["textSHA256"]
        or sha_tools["render_program"](expected_sha) != (source / "lean/Models/ARM64SHA256Image.lean").read_text()):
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
    """Require exact callee and relocation evidence for each imported leaf."""
    keys = {"importedCall", "importedCalls", "copyCall"} & record.keys()
    if spec is None:
        if keys:
            raise ValueError(f"{target}: unregistered imported call")
        return
    if spec in DERIVE.values():
        if keys != {"importedCalls"} or DERIVE.get(target.split("-")[-1]) != spec:
            raise ValueError(f"{target}: incomplete DeriveKeys evidence")
        DERIVE_CHECK["check_receipt"](target, record)
        return
    if spec in ENCODE.values():
        if keys != {"importedCalls"} or ENCODE.get(target.split("-")[-1]) != spec:
            raise ValueError(f"{target}: incorrect PacketEncode evidence")
        PACKET_ENCODE["check_receipt"](target, record)
        return
    if spec in HANDLE.values():
        if keys != {"importedCalls"} or HANDLE.get(target.split("-")[-1]) != spec:
            raise ValueError(f"{target}: incomplete dispatcher evidence")
        DISPATCH["check_receipt"](target, record, spec)
        return
    if spec in ENR.values():
        if keys != {"importedCalls"}:
            raise ValueError(f"{target}: incomplete ENR evidence")
        checker = ENR_CHECK if spec == ENR_ARM64 else ENR_X86_CHECK if spec == ENR_X86 else ENR_RV_CHECK
        checker["check_receipt"](target, record)
        return
    if spec in INIT.values() or spec in WHO.values():
        if keys != {"importedCalls"}:
            raise ValueError(f"{target}: missing public key evidence")
        SIGN_CHECK["check_key_receipt"](target, record, spec)
        return
    if spec in SIGNING:
        if keys != {"importedCall"}:
            raise ValueError(f"{target}: missing signing evidence")
        SIGN_CHECK["check_receipt"](target, record, spec)
        return
    if spec in ID_VERIFY_NONARM["VERIFY"].values():
        if keys != {"importedCall"}:
            raise ValueError(f"{target}: missing exact Verify evidence")
        ID_VERIFY_NONARM["check_receipt"](target, record, spec)
        for kind in ("runner", "node"):
            binding = record["importedCall"][kind]
            SIGN_CHECK["check_verifier_provider"](binding["provider"], binding, spec)
        return
    if spec == VERIFY_ARM64:
        imported = record.get("importedCall", {})
        if (keys != {"importedCall"} or imported.get("textSHA256") != spec["textSHA256"]
            or set(imported) != {"textSHA256", "archive", "runner", "node"}):
            raise ValueError(f"{target}: missing exact Verify evidence")
        archive = imported["archive"]
        os_name = target.split("-", 1)[0]
        symbol = "_" + spec["symbol"] if os_name == "macos" else spec["symbol"]
        if archive != {"offset": spec["offset"], "type": ARM64_RELOCATIONS[os_name], "symbol": symbol}:
            raise ValueError(f"{target}: Verify archive relocation differs")
        for kind in ("runner", "node"):
            binding = imported[kind]
            check_linked_receipt(target, record, kind, {k: v for k, v in binding.items() if k != "provider"},
                                 spec["offset"])
            provider = binding["provider"]
            linked = record[kind]
            SIGN_CHECK["check_verifier_provider"](provider, binding, spec)
            if (provider["sha256"] != linked["sha256"] or provider["mapped_text"] != linked["mapped_text"]
                or provider["file_offset"] != linked["file_offset"]
                or int(binding["destination"], 16) != provider["mapped_text"][0] + provider["entry_offset"]):
                raise ValueError(f"{target}/{kind}: nested verifier evidence refers to a different image")
        return
    if ctr_import(spec):
        helper = ctr_helper(spec)
        helper["check_receipt"](target, record)
        return
    if gcm_import(spec):
        if keys != {"copyCall"}:
            raise ValueError(f"{target}: incomplete message decryption evidence")
        helper = MESSAGE_DECRYPT if spec == GCM_ARM64 else MESSAGE_DECRYPT_X86
        helper["check_receipt"](target, record)
        return
    if spec == HASH_X86:
        if keys != {"importedCalls"}:
            raise ValueError(f"{target}: incomplete x86 Hash imported-call evidence")
        HASH_X86_HELPERS["check_receipt"](target, record, record["importedCalls"])
        return
    if spec in RV_CTR:
        if keys != {"importedCall"}:
            raise ValueError(f"{target}: incomplete RISC-V CTR evidence")
        rv_ctr_helper(spec)["check_receipt"](target, record)
        return
    if spec == GCM_RISCV64:
        if keys != {"copyCall"}:
            raise ValueError(f"{target}: incomplete RISC-V message decryption evidence")
        MESSAGE_DECRYPT_RISCV64["check_receipt"](target, record)
        return
    if spec == HASH_RISCV64:
        if keys != {"importedCalls", "copyCall"}:
            raise ValueError(f"{target}: incomplete RISC-V Hash evidence")
        HASH_RV_HELPERS["check_receipt"](target, record)
        return
    if spec == RANDOM_RISCV64:
        if keys != {"importedCall", "copyCall"}:
            raise ValueError(f"{target}: incomplete RISC-V Random evidence")
        RANDOM_RV_HELPERS["check_receipt"](target, record)
        return
    if spec == SHA256_RISCV64:
        if keys != {"importedCall", "copyCall"}:
            raise ValueError(f"{target}: incomplete RISC-V Reseed evidence")
        RESEED_RISCV64["check_receipt"](target, record)
        return
    if spec not in (HASH_ARM64, RANDOM_ARM64):
        if keys != {"importedCall"}:
            raise ValueError(f"{target}: expected the registered single imported call")
        check_one_receipt(target, record, spec, record["importedCall"])
        return
    if keys != {"importedCalls", "copyCall"}:
        raise ValueError(f"{target}: incomplete ARM64 imported-call and Copy evidence")
    evidence = record["importedCalls"]
    leaves = import_leaves(spec)
    if set(evidence) != {leaf["symbol"] for leaf in leaves}:
        raise ValueError(f"{target}: unexpected ARM64 import set")
    for leaf in leaves:
        check_one_receipt(target, record, leaf, evidence[leaf["symbol"]])
    copy = record["copyCall"]
    if set(copy) != {"archive", "runner", "node"}:
        raise ValueError(f"{target}: incomplete Copy edge evidence")
    site = (RANDOM_ARM64_COPY if spec == RANDOM_ARM64 else HASH["COPY_CALL"])["offset"]
    for kind in copy:
        linked = copy[kind]
        if kind != "archive":
            check_linked_receipt(target, record, kind, linked, site)
        elif (set(linked) != {"instruction", "destination"} or
              linked["instruction"] != hex(int(record[kind]["address"], 16) + site) or
              not re.fullmatch(r"0x[0-9a-f]+", linked["destination"])):
            raise ValueError(f"{target}: incomplete archived Copy edge")


def check_one_receipt(target, record, spec, evidence):
    if spec in (SHA256_X86, RANDOM_X86):
        RESEED_X86["check_receipt"](target, record, evidence, spec=spec)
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
        check_linked_receipt(target, record, kind, evidence[kind], spec["offset"])


def check_linked_receipt(target, record, kind, linked, offset):
    if set(linked) != {"instruction", "destination", "callEncoding"}:
        raise ValueError(f"{target}: incomplete {kind} linked call evidence")
    word = int.from_bytes(bytes.fromhex(linked["callEncoding"]), "little")
    immediate = word & 0x03ffffff
    if immediate & 0x02000000:
        immediate -= 0x04000000
    instruction = int(record[kind]["address"], 16) + offset
    if (not re.fullmatch(r"[0-9a-f]{8}", linked["callEncoding"])
        or word >> 26 != 0b100101
        or linked["instruction"] != hex(instruction)
        or linked["destination"] != hex(instruction + 4 * immediate)):
        raise ValueError(f"{target}: wrong {kind} linked call destination")


def check_linked_branches(trusted, work, image, lean, lean_path, docker, claims):
    """Check actual linked encodings with the ISA decoder used in Lean."""
    examples = []
    for claim in claims:
        if (claim["function"] in SIGN_CHECK["DIRECT_NODES"] or
                imported_call(claim) in (*ENCODE.values(), *HANDLE.values(), *DERIVE.values(), *SIGNING)):
            examples.append("import " + claim["expectedModule"])
        if imported_call(claim) in HANDLE.values():
            examples.append(f"import RlpModels.{claim['isa'].upper()}.Image")
    if any(imported_call(claim) == SHA256_X86 for claim in claims):
        examples.append("import ImportedProofs.Discv5ReseedX86_64.Image")
    if any(imported_call(claim) == RANDOM_X86 for claim in claims):
        examples.append("import ImportedProofs.Discv5RandomX86_64.Image")
    if any(imported_call(claim) == SHA256_ARM64 for claim in claims):
        examples.append("import ImportedProofs.Discv5ReseedARM64.Image")
    if any(imported_call(claim) == RANDOM_ARM64 for claim in claims):
        examples.append("import ImportedProofs.Discv5RandomARM64.Image")
    if any(imported_call(claim) == HASH_ARM64 for claim in claims):
        examples.append("import ImportedProofs.Discv5HashARM64.Selection")
    if any(imported_call(claim) == ENR_X86 for claim in claims):
        examples.extend(("import Requirements.Discv5ENRDecodeX86_64", "import RlpModels.X86_64.Image"))
    if any(imported_call(claim) == ENR_RV for claim in claims):
        examples.extend(("import Requirements.Discv5ENRDecodeRISCV64", "import RlpModels.RISCV64.Image"))
    if any(imported_call(claim) == ENR_ARM64 for claim in claims):
        examples.extend(("import Models.Discv5ENRDecodeARM64Image", "import RlpModels.ARM64.Image"))
    if any(imported_call(claim) == VERIFY_ARM64 for claim in claims):
        examples.append("import Models.Discv5IDVerifyARM64")
    for isa, spec in ID_VERIFY_NONARM["VERIFY"].items():
        if any(imported_call(claim) == spec for claim in claims):
            examples.append(f"import Requirements.Discv5IDVerify{isa.upper()}")
    if any(imported_call(claim) == GCM_ARM64 for claim in claims):
        examples.append("import ImportedProofs.Discv5MessageDecrypt.ARM64.Code")
    if any(imported_call(claim) == CTR_ARM64 for claim in claims):
        examples.append("import Requirements.Discv5SendWhoareyouARM64")
    if any(imported_call(claim) == CTR_PACKET_ARM64 for claim in claims):
        examples.append("import Requirements.Discv5PacketDecodeARM64")
    if any(imported_call(claim) == CTR_PACKET_X86 for claim in claims):
        examples.append("import Requirements.Discv5PacketDecodeX86_64")
    if any(imported_call(claim) == CTR_X86 for claim in claims):
        examples.append("import Requirements.Discv5SendWhoareyouX86_64")
    if any(imported_call(claim) == GCM_X86 for claim in claims):
        examples.append("import ImportedProofs.Discv5MessageDecrypt.X86_64.Code")
    if any(imported_call(claim) == HASH_X86 for claim in claims):
        examples.append("import ImportedProofs.Discv5HashX86_64.Call")
    if any(imported_call(claim) in (SHA256_X86, RANDOM_X86) for claim in claims):
        examples.append("set_option cbv.warning false")
    if any(imported_call(claim) == CTR_PACKET_RISCV64 for claim in claims):
        examples.append("import Requirements.Discv5PacketDecodeRISCV64")
    if any(imported_call(claim) == CTR_RISCV64 for claim in claims):
        examples.append("import Requirements.Discv5SendWhoareyouRISCV64")
    if any(imported_call(claim) == GCM_RISCV64 for claim in claims):
        examples.append("import ImportedProofs.Discv5MessageDecrypt.RISCV64.VirtualCall")
    if any(imported_call(claim) == HASH_RISCV64 for claim in claims):
        examples.append("import ImportedProofs.Discv5HashRISCV64.Calls")
    if any(imported_call(claim) == RANDOM_RISCV64 for claim in claims):
        examples.insert(0, "import ImportedProofs.Discv5RandomRISCV64.VirtualCall")
    if any(imported_call(claim) == SHA256_RISCV64 for claim in claims):
        examples = ["import ImportedProofs.Discv5ReseedRISCV64.CallSites", *examples,
                    "open LeanRV64D Discv5.Reseed.RISCV64"]
    if any(claim["function"] in SIGN_CHECK["DIRECT_NODES"] or
           imported_call(claim) in (*ENCODE.values(), *DERIVE.values(), *SIGNING) for claim in claims):
        examples.extend(("set_option maxRecDepth 34000", "set_option maxHeartbeats 4000000"))
    if any(imported_call(claim) in HANDLE.values() for claim in claims):
        examples.extend(("set_option maxRecDepth 65536", "set_option maxHeartbeats 12000000"))
    if any(imported_call(claim) == ENR_X86 for claim in claims):
        examples.extend(("set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000"))
    if any(imported_call(claim) == ENR_RV for claim in claims):
        examples.extend(("set_option maxRecDepth 65536", "set_option maxHeartbeats 12000000"))
    for claim in claims:
        spec = imported_call(claim)
        if claim["function"] in SIGN_CHECK["DIRECT_NODES"]:
            for target, record in sorted(claim["artifacts"].items()):
                examples.extend(SIGN_CHECK["node_bindings"](claim["function"], target, record))
            continue
        if spec is None:
            continue
        for target, record in sorted(claim["artifacts"].items()):
            check_receipt(target, record, spec)
            if spec in SIGNING:
                examples.extend(SIGN_CHECK["lean_bindings"](target, record))
                continue
            if spec in DERIVE.values():
                examples.extend(DERIVE_CHECK["lean_bindings"](target, record))
                continue
            if spec in HANDLE.values():
                examples.extend(DISPATCH["lean_bindings"](claim["isa"], record))
                continue
            if spec in ENCODE.values():
                examples.extend(PACKET_ENCODE["lean_bindings"](claim["isa"], record))
                continue
            if spec in ID_VERIFY_NONARM["VERIFY"].values():
                examples.extend(ID_VERIFY_NONARM["lean_bindings"](target, record))
                continue
            if spec == ENR_RV:
                examples.extend(ENR_RV_CHECK["lean_bindings"](target, record))
                continue
            if spec == ENR_X86:
                examples.extend(ENR_X86_CHECK["lean_bindings"](target, record))
                continue
            if spec == ENR_ARM64:
                examples.extend(ENR_CHECK["lean_bindings"](record))
                continue
            if spec == VERIFY_ARM64:
                for kind in ("runner", "node"):
                    layout = ID_VERIFY_ARM64_CHECK["target_layout"](target, kind)
                    caller = int(record[kind]["address"], 16)
                    verification = record["importedCall"][kind]
                    calls = {**record[kind]["localBindings"], spec["offset"]: verification}
                    for site, row in sorted((int(site), row) for site, row in calls.items()):
                        site_word = int.from_bytes(bytes.fromhex(row["callEncoding"]), "little")
                        destination = int(row["destination"], 16)
                        examples.extend((
                            f"example : (Discv5.IDVerify.ARM64.words .{layout})[{site // 4}]! = "
                            f"{site_word:#x}#32 := by decide +kernel",
                            f"example : Arm64.decode {site_word:#x}#32 = "
                            f"some (.bl ({destination:#x}#64 - ({caller:#x}#64 + {site}#64))) "
                            ":= by decide +kernel",
                        ))
                continue
            if ctr_import(spec):
                helper = ctr_helper(spec)
                examples.extend(helper["lean_bindings"](record))
                continue
            if gcm_import(spec):
                helper = MESSAGE_DECRYPT if spec == GCM_ARM64 else MESSAGE_DECRYPT_X86
                examples.extend(helper["lean_bindings"](record))
                continue
            if spec in RV_CTR:
                examples.extend(rv_ctr_helper(spec)["lean_bindings"](record))
                continue
            if spec == GCM_RISCV64:
                examples.extend(MESSAGE_DECRYPT_RISCV64["lean_bindings"](record))
                continue
            if spec == HASH_RISCV64:
                examples.extend(HASH_RV_HELPERS["lean_bindings"](record))
                continue
            if spec == RANDOM_RISCV64:
                examples.extend(RANDOM_RV_HELPERS["lean_bindings"](record))
                continue
            if spec == SHA256_RISCV64:
                examples.extend(RESEED_RISCV64["lean_bindings"](record))
                continue
            for kind in ("runner", "node"):
                if spec == RANDOM_ARM64:
                    entries = [record["importedCalls"][spec["symbol"]][kind], record["copyCall"][kind]]
                    caller = record[kind]["address"]
                    words = [f'{int.from_bytes(bytes.fromhex(row["callEncoding"]), "little"):#x}#32'
                             for row in entries]
                    sha, copy = [row["destination"] for row in entries]
                    examples.append(
                        f"example : Discv5.Random.ARM64.Relocations {caller}#64 {sha}#64 {copy}#64 "
                        f"⟨{', '.join(words)}⟩ := ⟨by decide +kernel, by decide +kernel⟩")
                    continue
                if spec == HASH_ARM64:
                    entries = [record["copyCall"][kind], *(record["importedCalls"][leaf["symbol"]][kind]
                               for leaf in import_leaves(spec))]
                    caller = record[kind]["address"]
                    words = [f'{int.from_bytes(bytes.fromhex(row["callEncoding"]), "little"):#x}#32'
                             for row in entries]
                    copy, sha, keccak = [row["destination"] for row in entries]
                    arguments = ", ".join(words)
                    examples += [
                        f"example : Discv5.Hash.ARM64.DigestRelocations {caller}#64 {sha}#64 {keccak}#64 "
                        f"⟨{arguments}⟩ := ⟨by decide +kernel, by decide +kernel⟩",
                        f"example : Arm64.decode {words[0]} = some (.bl ({copy}#64 - ({caller}#64 + 72#64))) "
                        ":= by decide +kernel",
                    ]
                    continue
                if spec == HASH_X86:
                    entries = [record["importedCalls"][leaf["symbol"]][kind] for leaf in import_leaves(spec)]
                    caller = record[kind]["address"]
                    words = [f'{int.from_bytes(bytes.fromhex(row["callEncoding"])[1:], "little"):#x}'
                             for row in entries]
                    sha, keccak = [row["destination"] for row in entries]
                    examples.append(
                        f"example : Discv5.Hash.X86_64.CallRelocation {caller}#64 {sha}#64 {keccak}#64 "
                        f"{words[0]} {words[1]} := ⟨by decide +kernel, by decide +kernel⟩")
                    continue
                linked = record["importedCall"][kind]
                if spec in (SHA256_X86, RANDOM_X86):
                    branch = int.from_bytes(bytes.fromhex(linked["callEncoding"])[1:], "little")
                    arguments = f'{record[kind]["address"]}#64 {linked["destination"]}#64 {branch:#x}'
                    if spec == RANDOM_X86:
                        examples += [f"example : Discv5.Random.X86_64.DirectCall {arguments} := by",
                                     "  unfold Discv5.Random.X86_64.DirectCall", "  cbv"]
                    else:
                        examples.append(f"example : Discv5.Reseed.X86_64.CallRelocation {arguments} := ⟨by cbv⟩")
                    continue
                branch = int.from_bytes(bytes.fromhex(linked["callEncoding"]), "little")
                arguments = f'{record[kind]["address"]}#64 {linked["destination"]}#64 {branch:#x}#32'
                examples.append(f"example : Discv5.Reseed.ARM64.CallRelocation {arguments} := ⟨by decide⟩")
    proof = work / "ImportedBranchBindings.lean"
    proof.write_text("\n".join(examples) + "\n")
    identity = any(identity_import(imported_call(claim)) or claim['function'] in SIGN_CHECK['DIRECT_NODES'] for claim in claims)
    command = docker(image, trusted, ((trusted, "ro"), (lean.parent.parent, "ro"), (work, "ro")),
                     stack_bytes=512 * 1024 ** 2)
    subprocess.run(command + ["env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
                              str(lean), "-DwarningAsError=true", "--tstack=400000", str(proof)], check=True)
    print("IMPORTED LINKED BRANCHES PASS")


KECCAK_REFERENCE_MODULE = "EthLib.Cryptography.Hash.Keccak"


def challenge_new(claim):
    return claim["function"] == "discv5_challenge_new" and claim["isa"] in {"arm64", "x86_64", "riscv64"}


def riscv_overlay(claim):
    return riscv_import(imported_call(claim)) or (challenge_new(claim) and claim["isa"] == "riscv64")


_SEED_LINK_SUFFIXES = {".olean", ".ilean", ".ir", ".c", ".o", ".a", ".lean", ".server", ".private", ".hash", ".trace"}
_IMPORT_CACHE = {}
_ENCODE_IMPORT_CACHE = {}


def link_or_copy(src, dst, *, follow_symlinks=True):
    """Hardlink immutable build artifacts on the same filesystem to avoid duplicating GBs on CI runners."""
    if os.path.lexists(dst):
        try:
            if os.path.samefile(src, dst):
                return dst
        except OSError:
            pass
        os.unlink(dst)
    try:
        if not os.path.islink(src):
            os.link(src, dst)
            return dst
    except OSError:
        pass
    return shutil.copy2(src, dst, follow_symlinks=follow_symlinks)


def unlink_lean_outputs(output):
    """Remove any hardlinked Lean outputs before recompiling a module in place."""
    output = Path(output)
    output.unlink(missing_ok=True)
    output.with_suffix(".ir").unlink(missing_ok=True)
    if output.parent.is_dir():
        for companion in output.parent.glob(output.name + ".*"):
            companion.unlink(missing_ok=True)


def _copy_seed_tree(src_root, dst_root, *, filter_lib=None):
    for current, dirs, files in os.walk(src_root):
        rel_dir = Path(current).relative_to(src_root)
        in_git = ".git" in rel_dir.parts
        in_git_pack = in_git and rel_dir.parts[-2:] == ("objects", "pack")
        out_dir = dst_root / rel_dir
        out_dir.mkdir(parents=True, exist_ok=True)
        for name in files:
            rel_file = rel_dir / name
            if filter_lib is not None and filter_lib(rel_file):
                continue
            src_file = Path(current) / name
            dst_file = out_dir / name
            if src_file.is_symlink():
                os.symlink(os.readlink(src_file), dst_file)
            elif ((not in_git and src_file.suffix in _SEED_LINK_SUFFIXES)
                  or (in_git_pack and src_file.suffix in {".pack", ".idx", ".rev"})):
                try:
                    os.link(src_file, dst_file)
                except OSError:
                    shutil.copy2(src_file, dst_file)
            else:
                shutil.copy2(src_file, dst_file)


def seed_matching_packages(seed, dst):
    """Reuse compiled Lake dependency checkouts whose manifest pins match identically."""
    if seed is None or seed == dst or not (seed / ".lake/packages").is_dir():
        return
    if git(seed, "status", "--porcelain", "--untracked-files=all"):
        return
    seed_tc, dst_tc = seed / "lean-toolchain", dst / "lean-toolchain"
    seed_mf, dst_mf = seed / "lake-manifest.json", dst / "lake-manifest.json"
    if not (seed_tc.is_file() and dst_tc.is_file() and seed_mf.is_file() and dst_mf.is_file()):
        return
    if seed_tc.read_bytes() != dst_tc.read_bytes():
        return
    seed_pkgs = {row["name"]: row for row in json.loads(seed_mf.read_text()).get("packages", [])}
    dst_pkgs = {row["name"]: row for row in json.loads(dst_mf.read_text()).get("packages", [])}
    key_fields = ("url", "rev", "subDir", "configFile", "manifestFile")
    for name, dst_row in dst_pkgs.items():
        seed_row = seed_pkgs.get(name)
        if seed_row is None or any(seed_row.get(k) != dst_row.get(k) for k in key_fields):
            continue
        src_pkg = seed / ".lake/packages" / name
        dst_pkg = dst / ".lake/packages" / name
        if not src_pkg.is_dir() or dst_pkg.exists():
            continue
        if (git(src_pkg, "rev-parse", "HEAD") != dst_row["rev"]
                or git(src_pkg, "status", "--porcelain", "--untracked-files=all")):
            continue
        _copy_seed_tree(src_pkg, dst_pkg)


def seed_crypto_lake(seed, dst, *, allow_keccak=False, allow_byteorder=False):
    """Reuse compiled Lake artifacts from an already-verified checkout of the same commit."""
    if seed is None or seed == dst or not (seed / ".lake").is_dir() or (dst / ".lake").exists():
        return
    if git(seed, "status", "--porcelain", "--untracked-files=all"):
        return
    if git(seed, "rev-parse", "HEAD") != git(dst, "rev-parse", "HEAD"):
        seed_matching_packages(seed, dst)
        return
    disallowed_prefixes = [
        Path("EthLib/Base/Fork"),
        Path("Models/SailPlatform/LeanRV64D/RiscvExtras"),
    ]
    if not allow_keccak:
        disallowed_prefixes.append(Path("EthLib/Cryptography/Hash/Keccak"))
    if not allow_byteorder:
        disallowed_prefixes.append(Path("EthLib/Base/ByteOrder"))

    def is_disallowed_lib(rel):
        if rel.parent == Path(".") and rel.name.startswith("Proofs."):
            return True
        for prefix in disallowed_prefixes:
            if rel.parent == prefix.parent and (rel.name == prefix.name or rel.name.startswith(prefix.name + ".")):
                return True
        return False

    if (seed / ".lake/packages").is_dir():
        _copy_seed_tree(seed / ".lake/packages", dst / ".lake/packages")
    if (seed / ".lake/build").is_dir():
        for entry in (seed / ".lake/build").iterdir():
            if entry.is_dir():
                _copy_seed_tree(entry, dst / ".lake/build" / entry.name,
                                filter_lib=(is_disallowed_lib if entry.name == "lib" else None))
            elif entry.is_file():
                (dst / ".lake/build").mkdir(parents=True, exist_ok=True)
                shutil.copy2(entry, dst / ".lake/build" / entry.name)
    # Also filter lib/lean specifically (copy_tree above checked relative to build/lib, so strip lean/<prefix>).
    lib_lean = dst / ".lake/build/lib/lean"
    if lib_lean.is_dir():
        for artifact in list(lib_lean.rglob("*")):
            if artifact.is_file() and is_disallowed_lib(artifact.relative_to(lib_lean)):
                artifact.unlink()


def prepare_supplier_checkout(trusted, root, isa, selected_source=None):
    """Clone and verify the exact pinned asm-crypto supplier commit without extra overlays."""
    supplier = Path(tempfile.mkdtemp(prefix=f"supplier-{isa}-", dir=root))
    git(supplier, "init", "-q")
    location = selected_source or f"https://github.com/bitminetech/{VERIFY_ARM64['repository']}.git"
    git(supplier, "fetch", "--quiet", "--depth", "1", str(location), VERIFY_ARM64["revision"])
    git(supplier, "checkout", "--quiet", "--detach", "FETCH_HEAD")
    git(supplier, "submodule", "update", "--init", "--depth", "1",
        "lean/Imports/arm64", "lean/Imports/sail-riscv-lean")
    if isa == "riscv64":
        RESEED_RISCV64["pinned_source"](supplier, trusted, git)
    else:
        pinned_source(supplier, trusted, VERIFY_ARM64, native_pin=supplier)
    return supplier


def build_overlay(trusted, claims, lean, lean_path, image, docker,
                  selected_source=None, selected_keccak=None, *, enr=False, crypto_seed=None):
    """Join exact checked declaration providers and compile only pinned local sources."""
    has_arm_gcm = any(imported_call(claim) == GCM_ARM64 for claim in claims)
    has_x86_gcm = any(imported_call(claim) == GCM_X86 for claim in claims)
    has_gcm = has_arm_gcm or has_x86_gcm
    challenge_claims = [claim for claim in claims if challenge_new(claim)]
    has_arm_hash = any(imported_call(claim) == HASH_ARM64 for claim in claims)
    has_x86_hash = any(imported_call(claim) in (HASH_X86, RANDOM_X86) for claim in claims)
    has_x86 = any(imported_call(claim) in (SHA256_X86, HASH_X86, RANDOM_X86, GCM_X86) for claim in claims)
    keccak_isas = tuple(isa for isa, present in (("arm64", has_arm_hash), ("x86_64", has_x86_hash)) if present)
    has_arm = any(imported_call(claim) in (SHA256_ARM64, HASH_ARM64, RANDOM_ARM64, GCM_ARM64)
                  for claim in claims)
    has_riscv = any(riscv_import(imported_call(claim)) for claim in claims)
    has_rv_hash = any(imported_call(claim) == HASH_RISCV64 for claim in claims)
    rv_ctr_consumers = [claim["expectedModule"] for claim in claims if imported_call(claim) in RV_CTR]
    has_rv_ctr = bool(rv_ctr_consumers)
    has_rv_gcm = any(imported_call(claim) == GCM_RISCV64 for claim in claims)
    if has_riscv and (has_x86 or has_arm):
        raise ValueError("RISC-V imported proofs require their separate audited environment")
    spec = SHA256_ARM64 if has_arm else SHA256_X86
    if has_riscv:
        spec = SHA256_RISCV64
    root = Path(tempfile.mkdtemp(prefix="imported-equal-", dir=trusted / ".lake"))

    def prepare(path, specification, local_source, *, native_pin=None, seed=None,
                allow_keccak=False, allow_byteorder=False):
        path.mkdir()
        git(path, "init", "-q")
        location = local_source or f"https://github.com/bitminetech/{specification['repository']}.git"
        git(path, "fetch", "--quiet", "--depth", "1", str(location), specification["revision"])
        git(path, "checkout", "--quiet", "--detach", "FETCH_HEAD")
        git(path, "submodule", "update", "--init", "--depth", "1",
            "lean/Imports/arm64", "lean/Imports/sail-riscv-lean")
        if has_gcm and native_pin is None:
            pinned_source(path, trusted, specification)
            return None
        if has_riscv:
            git(path, "fetch", "--quiet", "--depth", "1", str(location), RESEED_RISCV64["NATIVE_REVISION"])
            RESEED_RISCV64["pinned_source"](path, trusted, git)
            if has_rv_hash:
                HASH_RV_HELPERS["pinned_source"](path, git)
        else:
            pinned_source(path, trusted, specification, native_pin, keccak_isas)
        seed_crypto_lake(seed, path, allow_keccak=allow_keccak, allow_byteorder=allow_byteorder)
        modules = [specification["module"]]
        if has_riscv:
            modules.append("Proofs.Reference")
            if has_rv_hash:
                modules.append(HASH_RISCV64["keccak256"]["module"])
            if has_rv_gcm or has_rv_ctr:
                MESSAGE_DECRYPT_RISCV64["check_crypto_source"](path)
            if has_rv_ctr:
                modules.extend((CTR_RISCV64["module"], "Proofs.AES128CTR.RISCV64PublicFragment",
                                "Proofs.AES128CTR.RISCV64SailSites", "Proofs.AES128CTR.RISCV64Schedule",
                                "Proofs.Poly1305.RISCV64SailReplay"))
            if has_rv_gcm:
                modules.append(GCM_RISCV64["module"])
        if has_x86 and (native_pin is None or has_x86_hash or has_x86_gcm):
            for repo in (trusted, path):
                packages = json.loads((repo / "lake-manifest.json").read_text())["packages"]
                pinned = [item for item in packages if item["name"] == "x86lean"]
                if (len(pinned) != 1 or pinned[0]["url"] != "https://github.com/jyh/x86lean"
                    or pinned[0]["rev"] != "2a32a6ec0b5ddfe625f3720ac647082830390917"):
                    raise ValueError("native proofs do not use the same pinned x86 semantics")
            if native_pin is None and specification != SHA256_X86:
                modules.append(SHA256_X86["module"])
        if native_pin is not None:
            if has_gcm:
                git(path, "fetch", "--quiet", "--depth", "1", str(native_pin), MESSAGE_DECRYPT["CRYPTO_NATIVE"])
            if has_x86_gcm:
                MESSAGE_DECRYPT_X86["check_crypto_source"](path)
                modules.append(GCM_X86["module"])
            if has_arm_gcm:
                MESSAGE_DECRYPT["check_crypto_source"](path)
                modules.extend((GCM_ARM64["module"], SHA256_ARM64["module"],
                                "Proofs.AES128CTR.ARM64TraceFrames",
                                "Proofs.ARM64.ImportedLinearFetch", "Proofs.ARM64.ImportedTraceRelation",
                                "Proofs.HMACSHA256.ARM64Return", "Proofs.SHA512Blocks.ARM64PermissionReplay"))
            if has_arm_hash:
                modules.extend((HASH["KECCAK_ARM64"]["module"], "Proofs.HMACSHA256.ARM64Frame",
                                "Proofs.ARM64.ImportedLinearFetch"))
            if any(claim["isa"] == "arm64" for claim in challenge_claims):
                modules.extend(("Proofs.HMACSHA256.RegionSlice", "Proofs.Poly1305.ARM64Replay"))
            if has_x86_hash:
                modules.append(HASH_X86_HELPERS["KECCAK_X86"]["module"])
        subprocess.run(["lake", "build", *(f"+{module}:olean" for module in dict.fromkeys(modules))], cwd=path, check=True)
        if has_riscv:
            RESEED_RISCV64["pinned_sail"](path, trusted, git)
        return subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=path, text=True).strip()

    source = root / "source"
    source_allow_byteorder = bool(has_rv_hash or has_gcm or has_rv_gcm or has_rv_ctr or challenge_claims or enr)
    upstream_path = prepare(source, spec, selected_source, seed=crypto_seed,
                            allow_keccak=has_rv_hash, allow_byteorder=source_allow_byteorder)
    keccak = root / "keccak" if keccak_isas or has_gcm else None
    keccak_leaf = (HASH["KECCAK_ARM64"] if has_arm_hash else
                   HASH_X86_HELPERS["KECCAK_X86"] if has_x86_hash else GCM_ARM64 if has_arm_gcm else GCM_X86)
    keccak_seed = source if upstream_path is not None else crypto_seed
    keccak_path = (prepare(keccak, keccak_leaf, selected_keccak, native_pin=source,
                           seed=keccak_seed, allow_keccak=True, allow_byteorder=source_allow_byteorder)
                   if keccak is not None else None)
    mixed = root / "mixed"
    local_objects = trusted / ".lake/build/lib/lean"
    imported_objects = source / ".lake/build/lib/lean"
    allowed_overlap = {"Proofs.Baseline", "EthLib.Base.Bytes"}
    if has_rv_hash:
        allowed_overlap.update((KECCAK_REFERENCE_MODULE, "EthLib.Base.ByteOrder"))
    if has_gcm or has_rv_gcm or has_rv_ctr or challenge_claims or enr:
        allowed_overlap.add("EthLib.Base.ByteOrder")
    for artifact in sorted(imported_objects.rglob("*.olean")):
        relative = artifact.relative_to(imported_objects)
        if (local_objects / relative).is_file():
            module = ".".join(relative.with_suffix("").parts)
            same_model = module.startswith(("Arm64.", "LeanRV64D."))
            if module not in allowed_overlap and not same_model:
                raise ValueError(f"overlapping module providers for {module}")
    shutil.copytree(local_objects, mixed, copy_function=link_or_copy)
    if keccak is not None:
        keccak_objects = keccak / ".lake/build/lib/lean"
        for artifact in sorted(keccak_objects.rglob("*.olean")):
            relative = artifact.relative_to(keccak_objects)
            if (local_objects / relative).is_file():
                module = ".".join(relative.with_suffix("").parts)
                # The named imported scope uses the exact upstream Keccak provider.
                if (module not in allowed_overlap and module != KECCAK_REFERENCE_MODULE
                        and not module.startswith(("Arm64.", "LeanRV64D."))):
                    raise ValueError(f"local and Keccak module providers overlap for {module}")
        shutil.copytree(keccak_objects, mixed, dirs_exist_ok=True, copy_function=link_or_copy)
    # Preserve the SHA provider at its native pin. Keccak's theorem closure is
    # separately compared against its original declaration providers below.
    if not has_gcm:
        shutil.copytree(imported_objects, mixed, dirs_exist_ok=True, copy_function=link_or_copy)

    if has_rv_hash or has_rv_gcm or has_rv_ctr or challenge_claims or enr:
        # Preserve the registered local ByteOrder provider. The exact upstream
        # SHA, Keccak, and Packet closures are compared in this environment.
        byte_order = Path("EthLib/Base")
        for artifact in (local_objects / byte_order).glob("ByteOrder.olean*"):
            link_or_copy(artifact, mixed / byte_order / artifact.name)

    if enr:
        # The RLP and LoadBE obligations use the local EthLib pin, including
        # the split implementation of ofBE. Keep IR and kernel objects together.
        ir = Path("EthLib/Base/ByteOrder.ir")
        link_or_copy(local_objects / ir, mixed / ir)
        for obj in (local_objects / "EthLib/Base").glob("ByteOrder.olean*"):
            if not filecmp.cmp(obj, mixed / "EthLib/Base" / obj.name, shallow=False):
                raise ValueError("ENR ByteOrder object differs from the local pin")

    if not has_riscv:
        # Lean resolves a library prefix before its files. The different proof
        # builds can populate different modules from the same pinned package.
        built_sources = tuple(repo for repo in ((keccak,) if has_gcm else (source, keccak)) if repo is not None)
        for name, library, url, revision, providers in (
            ("Sail", "Sail", "https://github.com/rems-project/lean-sail",
             "079463134b9c50450b8393e1566a09fc492a34d9", (trusted, *built_sources)),
            ("x86lean", "X86", "https://github.com/jyh/x86lean",
             "2a32a6ec0b5ddfe625f3720ac647082830390917", (trusted, *built_sources)),
            ("mathlib", "Mathlib", "https://github.com/leanprover-community/mathlib4",
             "5e932f97dd25535344f80f9dd8da3aab83df0fe6", built_sources),
        ):
            if name == "x86lean" and not (has_x86_hash or has_x86_gcm):
                continue
            if name == "mathlib" and not (has_x86_hash or has_x86_gcm or challenge_claims):
                continue
            for repo in providers:
                manifest = json.loads((repo / "lake-manifest.json").read_text())["packages"]
                rows = [row for row in manifest if row["name"] == name]
                package = repo / ".lake/packages" / name
                if len(rows) != 1 or rows[0]["url"] != url or rows[0]["rev"] != revision:
                    raise ValueError(f"{name}: incompatible mixed proof package")
                if name == "Sail" and not package.is_dir():
                    continue
                if (git(package, "rev-parse", "HEAD") != revision
                    or git(package, "status", "--porcelain", "--untracked-files=all")):
                    raise ValueError(f"{name}: incompatible mixed proof package")
                package_lib = package / ".lake/build/lib/lean"
                artifacts = package_lib / library
                if artifacts.is_dir():
                    shutil.copytree(artifacts, mixed / library, dirs_exist_ok=True, copy_function=link_or_copy)
                    for top in package_lib.glob(f"{library}.*"):
                        if top.is_file():
                            link_or_copy(top, mixed / top.name)

    # Crypto uses a compatible superset of the Bytes declarations. Both original
    # source providers are checked against the resulting environment below.
    local = (trusted / "lean/Proofs/Baseline.lean").read_text()
    if not local.startswith("import Init\n"):
        raise ValueError("unexpected local baseline import header")
    baseline_source = keccak if has_gcm else source
    baseline = (baseline_source / "lean/Proofs/Baseline.lean").read_text()
    generated = mixed / "Proofs/Baseline.lean"
    generated.unlink(missing_ok=True)
    generated.write_text(baseline + "\n" + local.removeprefix("import Init\n"))
    unlink_lean_outputs(generated.with_suffix(".olean"))

    toolchain = lean.parent.parent
    combined_path = ":".join(path for path in (str(mixed), lean_path, upstream_path, keccak_path) if path)
    mounts = ((trusted, "ro"), (toolchain, "ro"), (mixed, "rw"))
    lean_env = ["env", f"LEAN_PATH={combined_path}", f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]
    command = docker(image, mixed, mounts, stack_bytes=512 * 1024 ** 2) + lean_env
    flags = ["-DwarningAsError=true", "--tstack=400000"]
    subprocess.run(command + flags + ["-R", str(mixed), "-o", str(generated.with_suffix(".olean")),
                                      str(generated)], check=True)
    if challenge_claims:
        for claim in challenge_claims:
            present = {"arm64": has_arm_hash, "x86_64": has_x86_hash,
                       "riscv64": any(imported_call(c) == RANDOM_RISCV64 for c in claims)}[claim["isa"]]
            if has_gcm or not present:
                raise ValueError(f"{claim['isa']} ChallengeNew requires the inherited Random SHA environment")
    if challenge_claims or has_rv_ctr:
        packet = root / "packet"
        relocated = root / "packet-namespaced"
        builder = trusted / "tests/runner/build_ethlib_packet_provider.py"
        for target, extra in ((packet, []), (relocated, ["--namespaced"])):
            subprocess.run([sys.executable, str(builder), "--lean", str(lean),
                            "--out", str(target), *extra], check=True)
        shutil.copytree(relocated / "EthLibPacket", mixed / "EthLibPacket", copy_function=link_or_copy)

    built = set()
    parser = trusted / "tests/runner/lean/EqualImports.lean"
    compile_command = docker(image, mixed, mounts, stack_bytes=512 * 1024 ** 2) + [
        "env", "LEAN_NUM_THREADS=1", f"LEAN_PATH={combined_path}", f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]

    challenge_models = {"Models.Discv5ChallengeNewARM64", "Models.Discv5ChallengeNewImage",
                        "Reference.Discv5ChallengeNew"}
    if has_x86_hash:
        challenge_models.add("Proofs.Discv5IDVerifyX86DecoderBridge")
    if any(imported_call(claim) == CTR_PACKET_RISCV64 for claim in claims):
        challenge_models.update("Reference.Discv5PacketDecode" + suffix
                                for suffix in ("", "Auth", "Bounds", "Layout", "Prefix", "Upstream"))

    def is_local_module(module):
        return module in challenge_models or bool(re.fullmatch(r"(?:ImportedProofs|Requirements)\.[A-Za-z0-9_.]+", module))

    def collect_local_graph(roots):
        graph = {}
        frontier = [m for m in roots if m not in built]
        while frontier:
            wave = []
            next_batch = []
            for module in frontier:
                if module in built or module in graph:
                    continue
                if not is_local_module(module):
                    raise ValueError(f"unsupported local imported-proof module {module}")
                relative = Path(*module.split(".")).with_suffix(".lean")
                module_source = trusted / "lean" / relative
                key = (str(lean), str(module_source.resolve()))
                if key not in _IMPORT_CACHE:
                    wave.append((key, module_source))
                next_batch.append((module, key))
            for i in range(0, len(wave), 300):
                chunk = wave[i:i + 300]
                out = subprocess.check_output(
                    [str(lean), "--run", str(parser), "--grouped", *(str(s) for _, s in chunk)],
                    cwd=trusted, text=True).splitlines()
                cur_key = None
                by_path = {str(s): k for k, s in chunk}
                for line in out:
                    if line.startswith("FILE\t"):
                        cur_key = by_path[line[5:]]
                        _IMPORT_CACHE[cur_key] = []
                    elif cur_key is not None:
                        _IMPORT_CACHE[cur_key].append(line)
            next_frontier = []
            for module, key in next_batch:
                if module in graph:
                    continue
                deps = [dep for dep in _IMPORT_CACHE.get(key, ())
                        if dep in challenge_models or dep.startswith(("ImportedProofs.", "Requirements."))]
                if module == "ImportedProofs.Discv5HashX86_64.ObservationCompatibility":
                    bridge = "Proofs.Discv5IDVerifyX86DecoderBridge"
                    if bridge not in deps:
                        deps.append(bridge)
                graph[module] = deps
                for dep in deps:
                    if dep not in built and dep not in graph:
                        next_frontier.append(dep)
            frontier = next_frontier
        return graph

    def compile_local_one(module):
        relative = Path(*module.split(".")).with_suffix(".lean")
        module_source = trusted / "lean" / relative
        source_root = trusted / "lean"
        if module == "ImportedProofs.Discv5HashX86_64.ObservationCompatibility":
            bridge = "Proofs.Discv5IDVerifyX86DecoderBridge"
            module_source = legacy_decoder_source(
                root, module_source, relative, bridge,
                trusted / "lean/Proofs/Discv5IDVerifyX86DecoderBridge.lean")
            source_root = root / "adapted"
        output = (mixed / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        unlink_lean_outputs(output)
        local_cmd = docker(image, mixed, mounts, stack_bytes=512 * 1024 ** 2) + [
            "env", f"LEAN_NUM_THREADS={_batch_threads()}", f"LEAN_PATH={combined_path}",
            f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]
        subprocess.run(local_cmd + flags + ["-R", str(source_root), "-o", str(output),
                                            str(module_source)], check=True)

    primary_roots = []
    for claim in claims:
        if imported_call(claim) is not None:
            primary_roots.append(claim["expectedModule"])
            primary_roots.extend(claim.get("supportModules", []))
    primary_graph = collect_local_graph(primary_roots)
    leaf_requirements = [m for m, deps in primary_graph.items() if m.startswith("Requirements.") and not deps]
    if leaf_requirements:
        build_decoder_batch(leaf_requirements, {m: [] for m in leaf_requirements}, compile_local_one)
        built.update(leaf_requirements)
        remaining = {m: [d for d in deps if d not in built] for m, deps in primary_graph.items() if m not in built}
    else:
        remaining = primary_graph
    if remaining:
        build_decoder_batch(list(remaining), remaining, compile_local_one)
    built.update(primary_graph)
    if challenge_claims:
        # The trusted support closure needs the pinned Random proof while building.
        # The candidate audit uses independently checked callee objects.
        random_modules = {"arm64": "Equal/Discv5RandomARM64.lean", "x86_64": "Equal/Discv5RandomX86_64.lean",
                          "riscv64": "Equal/Discv5RandomRISCV64.lean"}
        challenge_roots = []
        for claim in challenge_claims:
            module = Path(random_modules[claim["isa"]])
            out = (mixed / module).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            unlink_lean_outputs(out)
            subprocess.run(compile_command + flags + ["-R", str(trusted / "lean"), "-o", str(out),
                                                      str(trusted / "lean" / module)], check=True)
            challenge_roots.append(claim["expectedModule"])
            challenge_roots.extend(claim.get("supportModules", []))
        challenge_graph = collect_local_graph(challenge_roots)
        build_decoder_batch(list(challenge_graph), challenge_graph, compile_local_one)
        built.update(challenge_graph)
        packet_command = docker(image, mixed, (*mounts, (packet, "ro")), stack_bytes=512 * 1024 ** 2) + lean_env
        subprocess.run(packet_command + flags + ["--run", str(trusted / "tests/runner/lean/CheckEthLibPacketProvider.lean"),
                                          "--namespaced", str(packet), combined_path,
                                          "ImportedProofs.Discv5ChallengeNewReference"], check=True)

    check = trusted / "tests/runner/lean/CheckImportedOverlay.lean"
    post_checks = []
    if has_riscv:
        post_checks.append(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                              spec["module"], spec["checkedRoot"], spec["requirements"],
                                              *(c["expectedModule"] for c in claims if riscv_overlay(c))])
    if has_rv_ctr:
        packet_command = docker(image, mixed, (*mounts, (packet, "ro")), stack_bytes=512 * 1024 ** 2) + lean_env
        post_checks.append(packet_command + flags + ["--run", str(trusted / "tests/runner/lean/CheckEthLibPacketProvider.lean"),
                                                     "--namespaced", str(packet), combined_path, *rv_ctr_consumers])
        post_checks.append(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                              CTR_RISCV64["module"], CTR_RISCV64["checkedRoot"],
                                              CTR_RISCV64["requirements"], *rv_ctr_consumers])
        board = docker(image, mixed, mounts, stack_bytes=512 * 1024 ** 2) + [
            "env", f"LEAN_PATH={upstream_path}", f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]
        replay = trusted / "tests/runner/lean/ReplayEqual.lean"
        post_checks.append(board + flags + [
            "--run", str(replay), CTR_RISCV64["module"], CTR_RISCV64["checkedRoot"],
            "EthLib.Base.ByteOrder", "EthLib.Base.ByteOrder.ofBE_eq_foldl"])
    if has_rv_gcm:
        # The exact upstream OPEN root is audited independently. The local
        # consumer uses its own genuinely linked Linux User-mode call theorem.
        post_checks.append(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                              GCM_RISCV64["module"], GCM_RISCV64["checkedRoot"],
                                              GCM_RISCV64["requirements"], "Requirements.Discv5MessageDecryptRISCV64"])
        board = docker(image, mixed, mounts, stack_bytes=512 * 1024 ** 2) + [
            "env", f"LEAN_PATH={upstream_path}", f"PATH={lean.parent}:/usr/bin:/bin", str(lean)]
        replay = trusted / "tests/runner/lean/ReplayEqual.lean"
        post_checks.append(board + flags + [
            "--run", str(replay), GCM_RISCV64["module"], GCM_RISCV64["checkedRoot"],
            "EthLib.Base.ByteOrder", "EthLib.Base.ByteOrder.ofBE_eq_foldl"])
    if has_rv_hash:
        leaf = HASH_RISCV64["keccak256"]
        post_checks.append(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                              leaf["module"], leaf["checkedRoot"], leaf["requirements"],
                                              "Requirements.Discv5HashRISCV64"])
    for leaf, consumers in ((SHA256_ARM64, (SHA256_ARM64, HASH_ARM64, RANDOM_ARM64)),
                            (SHA256_X86, (SHA256_X86, HASH_X86, RANDOM_X86))):
        expected_modules = sorted(claim["expectedModule"] for claim in claims if imported_call(claim) in consumers)
        isa = "arm64" if leaf == SHA256_ARM64 else "x86_64"
        expected_modules.extend(claim["expectedModule"] for claim in challenge_claims if claim["isa"] == isa)
        if expected_modules:
            post_checks.append(command + flags + ["--run", str(check), lean_path, upstream_path, combined_path,
                                                  leaf["module"], leaf["theorem"], leaf["requirements"],
                                                  *expected_modules])
    for spec, leaf in ((HASH_ARM64, HASH["KECCAK_ARM64"]), (HASH_X86, HASH_X86_HELPERS["KECCAK_X86"]),
                       (GCM_ARM64, GCM_ARM64), (GCM_X86, GCM_X86)):
        consumers = sorted(claim["expectedModule"] for claim in claims if imported_call(claim) == spec)
        if consumers:
            post_checks.append(command + flags + ["--run", str(check), lean_path, keccak_path, combined_path,
                                                  leaf["module"], leaf["theorem"], leaf["requirements"],
                                                  *consumers])
    if len(post_checks) <= 1:
        for check_cmd in post_checks:
            subprocess.run(check_cmd, check=True)
    else:
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda cmd: subprocess.run(cmd, check=True), post_checks))
    return source, keccak, combined_path


RLP_ROOTS = {"RlpProofs": "Proofs", "RlpModels": "Models", "RlpReference": "Reference"}


def rlp_source(trusted, name):
    root = RLP_ROOTS[name.split(".", 1)[0]]
    return trusted / ".lake/enr-rlp/lean" / root / Path(*name.split(".")).with_suffix(".lean")


def build_decoder_batch(batch, imports, compile_one, *, max_workers=3):
    """Schedule independent files only after Lean reports all their imports ready."""
    if not batch:
        return
    names = set(batch)
    graph = TopologicalSorter({name: names.intersection(imports[name]) for name in batch})
    graph.prepare()
    pending = {}

    def run_with_threads(target, threads):
        _BATCH_THREADS.count = threads
        try:
            return compile_one(target)
        finally:
            _BATCH_THREADS.count = 1

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        while graph.is_active():
            ready = list(graph.get_ready())
            active = len(pending) + len(ready)
            threads = 1 if active > 1 else 2
            for name in ready:
                pending[pool.submit(run_with_threads, name, threads)] = name
            completed, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in completed:
                job.result()
                graph.done(pending.pop(job))


def prepare_rlp(trusted):
    """Use only the reviewed RLP sources. Compile their dependency closure in the consumer environment."""
    revision = ENR_CHECK["RLP_REVISION"]
    if (trusted / "platform/deps.sh").read_text().splitlines().count(f"fetch asm-rlp {revision}") != 1:
        raise ValueError("RLP proof and native build pins differ")
    source = trusted / ".lake/enr-rlp"
    if not source.exists():
        source.mkdir(parents=True)
        git(source, "init", "--quiet")
        git(source, "fetch", "--quiet", "--depth=1", "https://github.com/bitminetech/asm-rlp", revision)
        git(source, "checkout", "--quiet", "--detach", revision)
    if (git(source, "rev-parse", "HEAD") != revision or git(source, "status", "--porcelain", "--ignored")
        or (source / "lean-toolchain").read_bytes() != (trusted / "lean-toolchain").read_bytes()):
        raise ValueError("unreviewed asm-rlp source or toolchain")


def supplier_roots(supplier):
    # Never transfer Git metadata, source trees, the local overlay or a proof verdict.
    roots = [Path(".lake")]
    roots.extend(sorted(path.relative_to(supplier) for path in
                        (supplier / ".lake/packages").glob("*/.lake") if path.is_dir()))
    return [root / "build" / sub for root in roots for sub in ("lib/lean", "ir", "js")
            if (supplier / root / "build" / sub).is_dir()]


def supplier_digest(path, revision, supplier_revision, targets):
    identity = [revision, supplier_revision, sorted(targets)]
    digest = hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode() + b"\n")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def stage_supplier(supplier, targets, archive, revision):
    roots = supplier_roots(supplier)
    if Path(".lake/build/lib/lean") not in roots:
        raise ValueError("missing compiled proof supplier")
    subprocess.run(["tar", "--hard-dereference", "-I", "zstd -T2 -3", "-cf", archive, *roots],
                   cwd=supplier, check=True)
    return supplier_digest(archive, revision, git(supplier, "rev-parse", "HEAD"), targets)


def restore_supplier(supplier, targets, archive, revision, digest):
    # Only the producer job in this run supplies this digest. Bind the reviewed
    # checkout and the requested closure as well as the complete archive.
    actual = supplier_digest(archive, revision, git(supplier, "rev-parse", "HEAD"), targets)
    if actual != digest:
        raise ValueError("wrong proof supplier build or target inventory")
    for existing in supplier_roots(supplier):
        shutil.rmtree(supplier / existing)
    subprocess.run(["tar", "--zstd", "--no-same-owner", "-xf", archive], cwd=supplier, check=True)


def expected_digest(path, revision, isa):
    identity = [revision, isa]
    digest = hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode() + b"\n")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def stage_expected(trusted, archive, revision, isa):
    roots = supplier_roots(trusted)
    if Path(".lake/build/lib/lean") not in roots:
        raise ValueError("missing compiled expected build")
    subprocess.run(["tar", "--hard-dereference", "-I", "zstd -T2 -3", "-cf", archive, *roots],
                   cwd=trusted, check=True)
    return expected_digest(archive, revision, isa)


def restore_expected(trusted, archive, revision, isa, digest):
    actual = expected_digest(archive, revision, isa)
    if actual != digest:
        raise ValueError("wrong expected build archive or digest")
    for existing in supplier_roots(trusted):
        shutil.rmtree(trusted / existing)
    subprocess.run(["tar", "--zstd", "--no-same-owner", "-xf", archive], cwd=trusted, check=True)


def identity_overlay_digest(path, revision, isa, modules):
    identity = [revision, isa, sorted(modules)]
    digest = hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode() + b"\n")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def identity_overlay_entries(mixed, modules):
    entries = set()
    for _, relative in sorted(modules.values(), key=lambda pair: pair[1]):
        olean = relative.with_suffix(".olean")
        if not (mixed / olean).is_file():
            raise ValueError(f"missing compiled identity overlay module {olean}")
        entries.add(olean)
        for companion in (mixed / olean.parent).glob(olean.name + ".*"):
            if companion.is_file():
                entries.add(companion.relative_to(mixed))
        ir = relative.with_suffix(".ir")
        if (mixed / ir).is_file():
            entries.add(ir)
    for sub in ("EthLibIdentity", "EthLibPacket", "ImportedProofs", "Requirements",
                "Equal", "RlpProofs", "RlpModels", "RlpReference"):
        folder = mixed / sub
        if folder.is_dir():
            for artifact in folder.rglob("*"):
                if artifact.is_file():
                    entries.add(artifact.relative_to(mixed))
    proofs_dir = mixed / "Proofs"
    if proofs_dir.is_dir():
        for baseline in proofs_dir.glob("Baseline.*"):
            if baseline.is_file():
                entries.add(baseline.relative_to(mixed))
    return sorted(entries)


def stage_identity_overlay(mixed, modules, archive, revision, isa):
    entries = identity_overlay_entries(mixed, modules)
    if not entries:
        raise ValueError("missing compiled identity overlay entries")
    subprocess.run(["tar", "--hard-dereference", "-I", "zstd -T2 -3", "-cf", archive, *entries],
                   cwd=mixed, check=True)
    return identity_overlay_digest(archive, revision, isa, modules)


def restore_identity_overlay(mixed, modules, archive, revision, isa, digest):
    actual = identity_overlay_digest(archive, revision, isa, modules)
    if actual != digest:
        raise ValueError("wrong identity overlay build or target inventory")
    unpacked = Path(tempfile.mkdtemp(prefix="restored-overlay-", dir=mixed.parent))
    try:
        subprocess.run(["tar", "--zstd", "--no-same-owner", "-xf", archive], cwd=unpacked, check=True)
        for artifact in sorted(p for p in unpacked.rglob("*") if p.is_file()):
            rel = artifact.relative_to(unpacked)
            dst = mixed / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.unlink(missing_ok=True)
            link_or_copy(artifact, dst)
    finally:
        shutil.rmtree(unpacked, ignore_errors=True)
    for _, relative in modules.values():
        if not (mixed / relative).with_suffix(".olean").is_file():
            raise ValueError(f"restored identity overlay is missing {relative}")


def build_id_verify_overlay(trusted, lean, inherited_path, image, docker, native, supplier, supporting, isa,
                            *, enr=False, identity=True, signing=None, stage=None, restore=None, pre_restore_only=False,
                            seed_supplier=None, seed_only=False, stage_overlay=None, restore_overlay=None,
                            restored_seed=None):
    """Build one ISA's Identity closure in a fresh environment with audited providers."""
    if signing is None:
        signing = identity
    if seed_only and (stage is None or restore is not None or pre_restore_only or seed_supplier is not None):
        raise ValueError("supplier seed staging requires standalone --stage-supplier")
    if stage_overlay is not None and restore_overlay is not None:
        raise ValueError("cannot stage and restore identity overlay in the same call")
    if (stage_overlay is not None or restore_overlay is not None) and (stage is not None or pre_restore_only or seed_only):
        raise ValueError("identity overlay transfer requires a full overlay build")
    supplier_only = stage is not None or pre_restore_only
    if isa not in VERIFY or not supporting or (not inherited_path and not supplier_only):
        raise ValueError("Identity requires a registered architecture, Hash overlay, and support inventory")
    if native is None or supplier is None or git(supplier, "rev-parse", "HEAD") != VERIFY_ARM64["revision"]:
        raise ValueError("Identity requires the checked native SHA and verifier supplier revisions")
    native_revision = SHA256_ARM64["revision"]
    if git(native, "rev-parse", "HEAD") != (VERIFY[isa]["revision"] if isa == "riscv64" else native_revision):
        raise ValueError("Identity Hash requires the exact native SHA revision")
    if native != supplier:
        git(supplier, "fetch", "--quiet", "--depth", "1", str(native), native_revision)
    # The upstream Borrow and RLP proofs import Sail definitions from the submodule.
    git(supplier, "submodule", "update", "--init", "--depth", "1", "lean/Imports/sail-riscv-lean")
    for arch in ("arm64", "x86_64", "riscv64"):
        asm = f"asm/core/{arch}/secp256k1.s"
        if git(native, "rev-parse", f"HEAD:{asm}") != git(supplier, "rev-parse", f"HEAD:{asm}"):
            raise ValueError(f"native and checked verifier assembly differ for {arch}")

    modules = {}
    upstream = set()
    parser = trusted / "tests/runner/lean/EqualImports.lean"
    supplier_objects = supplier / ".lake/build/lib/lean"
    supplier_source_roots = (supplier / "lean", supplier / "lean/Imports/ethlib", supplier / "lean/Imports/ethlib-sha512", supplier / "lean/Reference/ethlib429")
    (trusted / ".lake").mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix="id-verify-equal-", dir=trusted / ".lake"))
    mixed = root / "lib"
    if not supplier_only:
        inherited = Path(inherited_path.split(":", 1)[0])
        shutil.copytree(inherited, mixed, copy_function=link_or_copy)
        builder = trusted / "tests/runner/build_ethlib_identity_provider.py"
        relocated = root / "identity"
        subprocess.run([sys.executable, str(builder), "--lean", str(lean), "--out", str(relocated),
                        "--namespaced"], check=True)
        shutil.copytree(relocated / "EthLibIdentity", mixed / "EthLibIdentity", copy_function=link_or_copy)

    def dependencies(source):
        key = (str(lean), str(source.resolve()))
        cached = _IMPORT_CACHE.get(key)
        if cached is not None:
            return list(cached)
        deps = subprocess.check_output([str(lean), "--run", str(parser), str(source)],
                                       cwd=trusted, text=True).splitlines()
        _IMPORT_CACHE[key] = list(deps)
        return deps

    def populate_imports(roots):
        seen = set()
        frontier = list(roots)
        while frontier:
            wave = []
            for name in frontier:
                if name in seen or name == "Proofs.Baseline":
                    continue
                seen.add(name)
                relative = Path(*name.split(".")).with_suffix(".lean")
                source = trusted / "lean" / relative
                if enr and name.split(".", 1)[0] in RLP_ROOTS:
                    source = rlp_source(trusted, name)
                    if not source.is_file() or source.is_symlink():
                        raise ValueError(f"missing reviewed asm-rlp module {name}")
                if source.is_file():
                    key = (str(lean), str(source.resolve()))
                    if key not in _IMPORT_CACHE:
                        wave.append((key, source))
            for i in range(0, len(wave), 300):
                chunk = wave[i:i + 300]
                out = subprocess.check_output(
                    [str(lean), "--run", str(parser), "--grouped", *(str(s) for _, s in chunk)],
                    cwd=trusted, text=True).splitlines()
                cur_key = None
                by_path = {str(s): k for k, s in chunk}
                for line in out:
                    if line.startswith("FILE\t"):
                        cur_key = by_path[line[5:]]
                        _IMPORT_CACHE[cur_key] = []
                    elif cur_key is not None:
                        _IMPORT_CACHE[cur_key].append(line)
            next_frontier = []
            for name in frontier:
                if name == "Proofs.Baseline":
                    continue
                relative = Path(*name.split(".")).with_suffix(".lean")
                source = trusted / "lean" / relative
                if enr and name.split(".", 1)[0] in RLP_ROOTS:
                    source = rlp_source(trusted, name)
                if source.is_file():
                    key = (str(lean), str(source.resolve()))
                    for dep in _IMPORT_CACHE.get(key, ()):
                        if dep not in seen:
                            next_frontier.append(dep)
            frontier = next_frontier

    imports = {}

    def visit(name, inventory):
        if name in inventory or name in upstream:
            return
        relative = Path(*name.split(".")).with_suffix(".lean")
        source = trusted / "lean" / relative
        if enr and name.split(".", 1)[0] in RLP_ROOTS:
            source = rlp_source(trusted, name)
            if not source.is_file() or source.is_symlink():
                raise ValueError(f"missing reviewed asm-rlp module {name}")
        if not source.is_file():
            if (any((root / relative).is_file() for root in supplier_source_roots)
                    or name.startswith("Mathlib.")):
                upstream.add(name)
            elif (not supplier_only
                  and not any((Path(path) / relative.with_suffix(".olean")).is_file()
                              for path in (str(mixed), *inherited_path.split(":")))
                  and not name.startswith(("Init", "Std."))):
                raise ValueError(f"missing pinned Identity dependency {name}")
            return
        if name == "Proofs.Baseline":
            return
        imports[name] = dependencies(source)
        for dependency in imports[name]:
            visit(dependency, inventory)
        inventory[name] = source, relative

    suffix = isa.upper()
    prefix = {"arm64": "ARM", "riscv64": "RISCV", "x86_64": "X86"}[isa]
    if seed_only:
        seed_targets = {f"Proofs.Secp256k1PointDouble.{prefix}Equal"}
        seed_batches = {
            "arm64": (
                ("+Proofs.P256PointLoad.ARMField:olean",),
                ("+Proofs.Ed25519ScalarMul.ARM64Trace:olean",),
                ("+Proofs.KzgFrMul.ARMTrace:olean",),
                ("+Proofs.Secp256k1ModSub.ARMSerial:olean",),
                ("+Proofs.P256ModPow.ARMPublicFlow:olean",),
            ),
            "x86_64": (
                ("+Proofs.P256PointLoad.X86Public:olean",),
                ("+Proofs.Ed25519ScalarMul.X86Trace:olean",),
                ("+Proofs.Ed25519ScalarAdd.X86Serial:olean",),
                ("+Proofs.Secp256k1ModSub.X86Effects:olean",),
                ("+Proofs.P256ModMul.X86Invocation:olean",),
            ),
            "riscv64": (
                ("ImportedRISCV64:leanArts", "RISCV64Platform:leanArts"),
                ("+Proofs.Poly1305.RISCV64SailSchedule:olean",),
                ("+Proofs.P256PointLoad.RISCVPublic:olean",),
                ("+Proofs.Ed25519ScalarMul.RISCV64Sail:olean",),
                ("+Proofs.Ed25519ScalarAdd.RISCVSerial:olean",),
                ("+Proofs.Secp256k1ModSub.RISCVEffects:olean",),
            ),
        }[isa]
        for batch in seed_batches:
            subprocess.run(["lake", "build", *batch], cwd=supplier, check=True)
        subprocess.run(["lake", "build", *(f"+{module}:olean" for module in sorted(seed_targets))],
                       cwd=supplier, check=True)
        return stage_supplier(supplier, seed_targets, *stage)
    seed_roots = list(supporting)
    if enr:
        if isa not in ENR:
            raise ValueError("unknown ENR architecture")
        prepare_rlp(trusted)
        if isa == "x86_64":
            seed_roots.append("Proofs.Discv5IDVerifyX86DecoderBridge")
        seed_roots.append(f"Requirements.Discv5ENRDecode{suffix}")
    for op in ("Verify", "Decompress"):
        seed_roots.append(f"Proofs.Secp256k1{op}.{prefix}Equal")
    if identity:
        seed_roots.append(f"Requirements.Discv5IDVerify{suffix}")
        if signing:
            for req in ("IDSign", "RecordBuild", "RecordChange", "Init", "OnWhoareyou", "OnDatagram", "Step"):
                seed_roots.append(f"Requirements.Discv5{req}{suffix}")
        for op in ("LiftX", "PointAdd", "PointDouble", "PointMul", "PointAffine", "PublicKey", "ECDH", "Sign"):
            seed_roots.append(f"Proofs.Secp256k1{op}.{prefix}Equal")
    populate_imports(seed_roots)

    if enr:
        if isa == "x86_64":
            visit("Proofs.Discv5IDVerifyX86DecoderBridge", modules)
        visit(f"Requirements.Discv5ENRDecode{suffix}", modules)
    pinned_providers = []
    for op in ("Verify", "Decompress"):
        module = f"Proofs.Secp256k1{op}.{prefix}Equal"
        theorem = f"Crypto.Secp256k1.{op}.{suffix}.secp256k1_{op.lower()}.equal"
        visit(module, modules)
        pinned_providers.append((module, theorem))
    if identity:
        visit(f"Requirements.Discv5IDVerify{suffix}", modules)
        if signing:
            for req in ("IDSign", "RecordBuild", "RecordChange", "Init", "OnWhoareyou", "OnDatagram", "Step"):
                visit(f"Requirements.Discv5{req}{suffix}", modules)
    if identity or enr:
        # Include the model imports even for standalone ENR image verification.
        for module in dependencies(trusted / "tests/runner/lean/SigningImages.lean"):
            if module == "Init" or module.startswith(("Init.", "Std.")):
                continue
            if not module.startswith("Models."):
                raise ValueError(f"unexpected signing image provider {module}")
            visit(module, modules)
    for module in supporting:
        visit(module, modules)
    if any(module not in modules for module in supporting):
        raise ValueError(f"the pinned {isa} identity environment did not resolve its support sources")
    _, encode_supplier, _ = encode_plan(
        trusted, isa, message=True, reply=True, talk=True, ping=True, nodes=True,
        pack=True, requests=True, lookup=True, lookup_start=True, request_end=True,
        on_findnode=True, on_pong=True, on_nodes=True, timers=True, dispatch=True,
        on_packet=True, handshake=True)
    upstream.update(encode_supplier)
    upstream.update({
        "arm64": (
            SHA256_ARM64["module"],
            HASH["KECCAK_ARM64"]["module"],
            GCM_ARM64["module"],
            CTR_ARM64["module"],
            *(leaf["module"] for leaf in import_leaves(ENCODE["arm64"])),
            "Proofs.AES128CTR.ARM64PlatformFrame",
            "Proofs.AES128CTR.ARM64Scheduling",
            "Proofs.AES128CTR.ARM64TraceFrames",
            "Proofs.ARM64.ImportedLinearFetch",
            "Proofs.ARM64.ImportedLoadedWords",
            "Proofs.ARM64.ImportedTraceRelation",
            "Proofs.ARM64.LinkedExecution",
            "Proofs.HMACSHA256.ARM64Frame",
            "Proofs.HMACSHA256.ARM64FrameTrace",
            "Proofs.HMACSHA256.ARM64Return",
            "Proofs.HMACSHA256.RegionSlice",
            "Proofs.Poly1305.ARM64Replay",
            "Proofs.SHA512Blocks.ARM64PermissionReplay",
        ),
        "x86_64": (
            SHA256_X86["module"],
            HASH_X86_HELPERS["KECCAK_X86"]["module"],
            GCM_X86["module"],
            CTR_X86["module"],
            *(leaf["module"] for leaf in import_leaves(ENCODE["x86_64"])),
            "Proofs.AES128CTR.X86PlatformFrame",
            "Proofs.HMACSHA256.ARM64FrameTrace",
        ),
        "riscv64": (
            SHA256_RISCV64["module"],
            HASH_RISCV64["keccak256"]["module"],
            GCM_RISCV64["module"],
            CTR_RISCV64["module"],
            *(leaf["module"] for leaf in import_leaves(ENCODE["riscv64"])),
            "Proofs.AES128CTR.RISCV64PublicFragment",
            "Proofs.AES128CTR.RISCV64SailSites",
            "Proofs.AES128CTR.RISCV64Schedule",
            "Proofs.Poly1305.RISCV64SailReplay",
            "Proofs.Reference",
        ),
    }[isa])
    if pre_restore_only:
        if restore is None:
            raise ValueError("pre-restore requires a trusted supplier archive")
        # Materialize manifest package checkouts before unpacking compiled supplier artifacts.
        subprocess.run(["lake", "build", "+EthLib.Base.Bytes:olean"], cwd=supplier, check=True)
        restore_supplier(supplier, upstream, *restore)
        return supplier
    if restored_seed is not None:
        if restore is not None or supplier_only:
            raise ValueError("cannot combine archive restore or staging with pre-restored supplier seed")
        if git(restored_seed, "rev-parse", "HEAD") != git(supplier, "rev-parse", "HEAD"):
            raise ValueError("restored supplier seed revision differs")
        if restored_seed != supplier:
            for existing in supplier_roots(supplier):
                shutil.rmtree(supplier / existing)
            for rel_root in supplier_roots(restored_seed):
                _copy_seed_tree(restored_seed / rel_root, supplier / rel_root)
    elif restore is not None:
        restore_supplier(supplier, upstream, *restore)
    if stage is not None and seed_supplier is not None:
        seed_archive, seed_sha256 = seed_supplier
        actual_sha = hashlib.sha256()
        with seed_archive.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                actual_sha.update(block)
        if actual_sha.hexdigest() != seed_sha256:
            raise ValueError("wrong seed supplier archive digest")
        subprocess.run(["lake", "build", "+EthLib.Base.Bytes:olean"], cwd=supplier, check=True)
        for existing in supplier_roots(supplier):
            shutil.rmtree(supplier / existing)
        subprocess.run(["tar", "--zstd", "--no-same-owner", "-xf", seed_archive], cwd=supplier, check=True)
    # Lake must validate the full closure even on the second runner.
    ordered_upstream = sorted(upstream)
    if stage is not None:
        for index in range(0, len(ordered_upstream), 2):
            batch = ordered_upstream[index:index + 2]
            subprocess.run(["lake", "build", *(f"+{module}:olean" for module in batch)],
                           cwd=supplier, check=True)
        return stage_supplier(supplier, upstream, *stage)
    subprocess.run(["lake", "build", *(f"+{module}:olean" for module in ordered_upstream)],
                   cwd=supplier, check=True)
    supplier_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=supplier,
                                           text=True).strip()
    def manifest_packages(provider):
        rows = json.loads((provider / "lake-manifest.json").read_text())["packages"]
        packages = {row["name"]: row for row in rows}
        if len(packages) != len(rows):
            raise ValueError("duplicate pinned supplier package names")
        return packages

    original_packages = manifest_packages(native)
    extended_packages = manifest_packages(supplier)
    shared = set(original_packages) & set(extended_packages)
    mathlib_revision = "5e932f97dd25535344f80f9dd8da3aab83df0fe6"
    if ("mathlib" not in shared or extended_packages["mathlib"]["rev"] != mathlib_revision
        or extended_packages["mathlib"]["url"] != "https://github.com/leanprover-community/mathlib4"):
        raise ValueError("Identity requires the exact shared mathlib source pin")
    extended_objects = set()
    for name in sorted(shared):
        original, extended = original_packages[name], extended_packages[name]
        if (original["url"], original["rev"], original.get("subDir")) != (
            extended["url"], extended["rev"], extended.get("subDir")
        ):
            raise ValueError(f"shared Identity package pin differs for {name}")
        for provider in (native, supplier):
            package = provider / ".lake/packages" / name
            if (git(package, "rev-parse", "HEAD") != extended["rev"]
                or git(package, "status", "--porcelain", "--untracked-files=all")):
                raise ValueError(f"reviewed Identity package source differs for {name}")
        build_path = supplier / ".lake/packages" / name
        if extended.get("subDir"):
            build_path /= extended["subDir"]
        objects = str(build_path / ".lake/build/lib/lean")
        if objects not in supplier_path.split(":"):
            raise ValueError(f"missing built Identity package {name}")
        extended_objects.add(objects)
    # Use the verifier's byte-order definitions in the isolated Identity
    # environment. The original Hash provider is preserved for comparison below.
    replacements = {"EthLib/Base/ByteOrder.olean", "EthLib/Base/Proofs/ByteOrder.olean"}
    if isa == "x86_64":
        replacements.update(("Models/X86SHA256Decode.olean", "Proofs/X86_64/Observations.olean"))
    if any(not (supplier_objects / path).is_file() for path in replacements):
        raise ValueError("missing exact Identity verifier compatibility objects")
    # Preserve the other native Hash provider objects.
    for artifact in sorted(supplier_objects.rglob("*.olean")):
        relative = artifact.relative_to(supplier_objects)
        target = mixed / relative
        ir = artifact.with_suffix(".ir")
        if target.is_file() and relative.as_posix() not in replacements:
            # IR is needed by kernel-derived decision procedures. Its provider
            # must agree with each already present object fragment.
            fragments = [p for p in artifact.parent.glob(artifact.name + "*") if not p.name.endswith(".hash")]
            if ir.is_file() and not target.with_suffix(".ir").exists() and all(
                (target.parent / p.name).is_file() and filecmp.cmp(p, target.parent / p.name, shallow=False)
                for p in fragments
            ):
                link_or_copy(ir, target.with_suffix(".ir"))
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        for companion in artifact.parent.glob(artifact.name + "*"):
            link_or_copy(companion, target.parent / companion.name)
        if ir.is_file():
            link_or_copy(ir, target.with_suffix(".ir"))

    # Lean resolves a package namespace to one root. The supplier built a
    # larger closure at the same source pins as the earlier Hash providers.
    shared_paths = [path for path in supplier_path.split(":") if path in extended_objects]
    for path in shared_paths:
        objects = Path(path)
        if not objects.is_dir():
            continue
        for namespace in objects.iterdir():
            if not namespace.is_dir() or not (mixed / namespace.name).is_dir():
                continue
            for artifact in (*namespace.rglob("*"), *objects.glob(f"{namespace.name}.*")):
                if not artifact.is_file():
                    continue
                target = mixed / artifact.relative_to(objects)
                if not target.is_file():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    link_or_copy(artifact, target)
    paths = (str(mixed), *shared_paths, *inherited_path.split(":"), *supplier_path.split(":"))
    combined = ":".join(dict.fromkeys(paths))
    def compile_in(objects, path, inventory, force=()):
        base_command = docker(image, objects, ((trusted, "ro"), (lean.parent.parent, "ro"), (objects, "rw")), stack_bytes=512 * 1024 ** 2)
        def compile_one(name):
            command = base_command + ["env", f"LEAN_NUM_THREADS={_batch_threads()}", f"LEAN_PATH={path}",
                                      f"PATH={lean.parent}:/usr/bin:/bin",
                                      str(lean), "-DwarningAsError=true", "--tstack=400000"]
            source, relative = inventory[name]
            output = (objects / relative).with_suffix(".olean")
            if output.is_file() and name not in force:
                return
            output.parent.mkdir(parents=True, exist_ok=True)
            unlink_lean_outputs(output)
            source_root = root / "adapted" if source.is_relative_to(root / "adapted") else trusted / "lean"
            if name.split(".", 1)[0] in RLP_ROOTS:
                if not enr or source != rlp_source(trusted, name):
                    raise ValueError(f"wrong RLP proof provider for {name}")
                source_root = source.parents[len(relative.parts) - 1]
                # The pinned upstream Lake library includes style warnings. Keep
                # warning-as-error for all correctness diagnostics and local files.
                style = ("unnecessarySeqFocus", "unnecessarySimpa", "unreachableTactic",
                         "unusedSimpArgs", "unusedTactic", "unusedVariables")
                if name == "RlpProofs.MeasureWrittenRange":
                    # The pinned file still spells Nat.lt_succ_of_lt as Nat.lt.step.
                    style += ("deprecated",)
                options = [f"-Dweak.linter.{key}=false" for key in style]
            else:
                options = []
            subprocess.run(command + options + ["-R", str(source_root), "-o", str(output), str(source)], check=True)

        # Keep provider replacement and audit order fixed. Parallelize all
        # independent overlay modules strictly respecting Lean import order.
        build_decoder_batch(list(inventory), imports, compile_one)

    if isa == "x86_64":
        compatibility = "ImportedProofs.Discv5HashX86_64.ObservationCompatibility"
        bridge = "Proofs.Discv5IDVerifyX86DecoderBridge"
        source, relative = modules[compatibility]
        generated = legacy_decoder_source(root, source, relative, bridge, modules[bridge][0])
        modules.pop(bridge)
        modules[compatibility] = generated, relative
        imports[compatibility] = [bridge]
        modules = {bridge: (trusted / "lean/Proofs/Discv5IDVerifyX86DecoderBridge.lean",
                            Path("Proofs/Discv5IDVerifyX86DecoderBridge.lean")), **modules}
        force = {name for name in modules if name.startswith(("ImportedProofs.Discv5HashX86_64.",
                                                           "Equal.Discv5HashX86_64",
                                                           "Requirements.Discv5HashX86_64"))}
    else:
        force = set()

    if any(f"Requirements.Discv5{caller}{suffix}" in supporting for caller in ("OnAddNode", "NodesRecord")):
        # The ordinary NodeAdd closure uses the local EthLib digest. Rebuild
        # the consumers of Keccak in the checked decoder environment. No
        # equality between different digest implementations is assumed.
        force.update({"Reference.Discv5ENRDecodeEthLib", "Reference.Discv5NodeAddProvenance",
                      "Proofs.Discv5OnAddNodeRouting", "Proofs.Discv5OnAddNodeProvenance",
                      f"Equal.Discv5NodeAdd{suffix}", f"Equal.Discv5ENRDecode{suffix}"})
        if not force.issubset(modules):
            raise ValueError(f"missing joint ENR dependencies: {sorted(force.difference(modules))}")
    if restore_overlay is not None:
        restore_identity_overlay(mixed, modules, *restore_overlay)
    else:
        compile_in(mixed, combined, modules, set(supporting) | force)

    if pinned_providers:
        checker = trusted / "tests/runner/lean/CheckIdentityProvider.lean"
        command = docker(image, mixed, ((trusted, "ro"), (lean.parent.parent, "ro")),
                         stack_bytes=512 * 1024 ** 2)
        command += ["env", f"PATH={lean.parent}:/usr/bin:/bin", str(lean),
                    "--tstack=400000", "-DwarningAsError=true", "--run", str(checker)]
        audits = [(supplier_path, module, theorem, "exact") for module, theorem in pinned_providers]
        hash_module = f"Equal.Discv5Hash{suffix}"
        original_hash = root / "hash-original"
        shutil.copytree(inherited, original_hash, copy_function=link_or_copy)
        original_hash_path = f"{original_hash}:{inherited_path}"
        hash_sources = {hash_module: modules[hash_module]}
        if isa == "riscv64":
            copy_module = "Equal.Discv5CopyRISCV64"
            hash_sources = {copy_module: modules[copy_module], **hash_sources}
        compile_in(original_hash, original_hash_path, hash_sources)
        audits.append((original_hash_path, hash_module, f"{suffix}.discv5_hash.equal", "exact"))
        for original_path, module, theorem, mode in audits:
            subprocess.run(command + [original_path, combined, module, theorem, mode], check=True)
    if stage_overlay is not None:
        return stage_identity_overlay(mixed, modules, *stage_overlay)
    return combined


def legacy_decoder_source(root, source, relative, bridge, bridge_source):
    """Use the reviewed decoder verbatim in a namespace separate from the new x86 provider."""
    pinned_digest = "32c824c05454139c9a7d55390ccdefc67adbd1ffd3cffc1ffd8de8f2d2def89f"
    if hashlib.sha256(source.read_bytes()).hexdigest() != pinned_digest:
        raise ValueError("unexpected pinned Hash decoder source")
    original = source.read_text().split("open X86\n", 1)[1].rsplit("end Crypto.X86_64", 1)[0].strip()
    bridge_source = bridge_source.read_text()
    legacy = bridge_source.split("namespace LegacyHashDecoder\n", 1)[1].split("end LegacyHashDecoder", 1)[0].strip()
    if original != legacy:
        raise ValueError("the isolated legacy decoder must retain every original declaration")
    generated = root / "adapted" / relative
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(f"import {bridge}\n")
    return generated


def check_message_sha(crypto, isa):
    """Tie the joint SHA theorem to the image used at the registered Random call."""
    leaf = {"arm64": SHA256_ARM64, "x86_64": SHA256_X86, "riscv64": SHA256_RISCV64}[isa]
    if isa == "riscv64":
        if git(crypto, "rev-parse", "HEAD") != leaf["revision"]:
            raise ValueError("unexpected RISC-V SHA provider")
        return leaf
    path = f"asm/core/{isa}/sha256.s"
    if git(crypto, "rev-parse", f"HEAD:{path}") != git(crypto, "rev-parse", f"{leaf['revision']}:{path}"):
        raise ValueError(f"{isa}: SHA-256 sources differ between pins")
    models = crypto / "lean/Models"
    if isa == "arm64":
        source = (models / "ARM64SHA256Image.lean").read_text()
        body = b"".join(int(w, 16).to_bytes(4, "little") for w in re.findall(r"0x([0-9a-f]{8})#32", source))
    else:
        source = (models / "X86SHA256Image.lean").read_text()
        body = bytes.fromhex(" ".join(re.findall(r"0x([a-f0-9]{2})\b", source)))
    if hashlib.sha256(body).hexdigest() != leaf["textSHA256"]:
        raise ValueError(f"{isa}: joint SHA-256 image differs from the exact Random callee")
    return leaf


def routing_keccak_sources(trusted, root):
    """Preserve the ordinary routing hash beside the x86 Random provider.

    The receiver wrappers import the NodeAdd machine model for stack proofs.
    Its ENR reference uses the ordinary EthLib keccak256 and DIGEST_LEN,
    while Random's x86 observation model imports the crypto pin. Keep both
    definitions by moving only the ordinary hash to its own namespace.
    """
    local = trusted / "lean"
    original = "EthLib.Cryptography.Hash.Keccak"
    renamed = "EthLibRouting.Cryptography.Hash.Keccak"
    module = Path(*original.split(".")).with_suffix(".lean")
    digest = json.loads((local / "Imports/ethlib.lock.json").read_text())["sha256"][str(module)]
    pinned = (local / "Imports/ethlib" / module).read_bytes()
    if hashlib.sha256(pinned).hexdigest() != digest:
        raise ValueError("unexpected ordinary routing Keccak source")
    sources = []
    for relative in (module, Path("Reference/Discv5ENRDecodeEthLib.lean"),
                     Path("Reference/Discv5NodeAddProvenance.lean")):
        source = pinned.decode() if relative == module else (local / relative).read_text()
        if source.count(original) != 2 or (relative != module and f"import {original}\n" not in source):
            raise ValueError(f"unexpected ordinary Keccak dependency in {relative}")
        output = Path(*renamed.split(".")).with_suffix(".lean") if relative == module else relative
        target = root / output
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(source.replace(original, renamed))
        sources.append(output)
    return sources


def reply_scalar_source(trusted, root):
    """Bind the RLP scalar reader to the ordinary pin under the Packet namespace.

    The crypto provider needs its own ByteOrder.ofBE. The encoding declarations
    shared by MsgFinish are checked without translation. The ordinary closure
    audit compares the reader after the single namespace substitution.
    """
    imports = trusted / "lean/Imports"
    module = Path("EthLib/Base/ByteOrder.lean")
    if (imports / "ethlib" / module).read_bytes() != (imports / "ethlib-packet" / module).read_bytes():
        raise ValueError("Reply needs the ordinary ByteOrder pin in the namespaced Packet environment")
    relative = Path("EthLib/Serialization/Rlp/Scalar.lean")
    source = (imports / "ethlib" / relative).read_text()
    header = "public import EthLib.Serialization.Rlp.Decode"
    reader = "Base.ByteOrder.ofBE"
    if source.count(header) != 1 or source.count(reader) != 1:
        raise ValueError("unexpected RLP scalar reader imports or decoder")
    out = root / relative
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(source.replace(header, header + "\npublic import EthLibPacket.Base.ByteOrder")
                   .replace(reader, "EthLibPacket." + reader))
    return relative


def lookup_distance_sources(trusted, root):
    """Keep the distance reader and its node-ID conversion on one ordinary pin."""
    imports = trusted / "lean/Imports"
    module = Path("EthLib/Base/ByteOrder.lean")
    if (imports / "ethlib" / module).read_bytes() != (imports / "ethlib-packet" / module).read_bytes():
        raise ValueError("LookupAdvance needs the ordinary ByteOrder pin in the Packet namespace")
    sources = (Path("EthLib/Networking/Discv5/Distance.lean"),
               Path("Reference/Discv5LogDistance.lean"), Path("Proofs/Discv5LogDistanceEthLib.lean"))
    for relative in sources:
        provider = imports / "ethlib" if relative == sources[0] else trusted / "lean"
        source = (provider / relative).read_text()
        if "EthLib.Base.ByteOrder" not in source:
            raise ValueError(f"unexpected distance imports in {relative}")
        if relative == sources[0]:
            if source.count("Base.ByteOrder.ofBE") != 2:
                raise ValueError("unexpected EthLib distance reader")
            source = source.replace("Base.ByteOrder.ofBE", "EthLibPacket.Base.ByteOrder.ofBE")
        output = root / relative
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(source.replace("EthLib.Base.ByteOrder", "EthLibPacket.Base.ByteOrder"))
    return sources


def ping_load_be_sources(trusted, root):
    """Keep ItemUInt and the RLP scalar reader on the same pinned ofBE."""
    imports = trusted / "lean/Imports"
    module = Path("EthLib/Base/ByteOrder.lean")
    if (imports / "ethlib" / module).read_bytes() != (imports / "ethlib-packet" / module).read_bytes():
        raise ValueError("OnPing needs the ordinary ByteOrder pin in the namespaced Packet environment")
    sources = []
    for group in ("Reference", "Proofs"):
        relative = Path(group) / "Discv5LoadBE.lean"
        source = (trusted / "lean" / relative).read_text()
        if "EthLib.Base.ByteOrder" not in source:
            raise ValueError(f"unexpected LoadBE reference in {relative}")
        output = root / relative
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(source.replace("EthLib.Base.ByteOrder", "EthLibPacket.Base.ByteOrder"))
        sources.append(relative)
    return sources


def encode_plan(trusted, isa, *, message=False, reply=False, talk=False, ping=False, nodes=False, pack=False, requests=False, lookup=False, lookup_start=False, request_end=False, on_findnode=False, on_pong=False, on_nodes=False, timers=False, dispatch=False, on_packet=False, handshake=False):
    """Collect the pinned encoder imports for scheduling in the joint environment.

    The parser is only a scheduler. Lean checks the actual imports and the
    existing declaration and dependency audits cover the resulting environment.
    """
    arch = isa.upper()
    native = {f"Equal.Discv5{name}{arch}" for name in ("Copy", "StoreBE")}
    native.update(("EthLib.Cryptography.Hash.Keccak", "EthLib.Base.ByteOrder"))
    supplier = set()
    graph = {}
    todo = [f"Requirements.Discv5PacketEncode{arch}", f"ImportedProofs.Discv5PacketEncode.{arch}RunEnd"]
    # Scalar and LoadBE are rebuilt against the ordinary byte reader in
    # EthLibPacket. Recompile their equivalence proof in that environment
    # even in a packet-only job with no authenticated record provider.
    joint = {"Proofs.Discv5ItemUIntEthLib"} if on_findnode or on_pong or on_nodes else set()
    if handshake:
        if not (dispatch and on_nodes):
            raise ValueError("OnHandshake needs the joint record and handler providers")
        todo.append(f"Requirements.Discv5OnHandshake{arch}")
        joint.update(("Reference.Discv5OnHandshake", f"Equal.Discv5IDVerify{arch}",
                      f"Equal.Discv5DeriveKeys{arch}"))
        joint.update(f"{group}.Discv5{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("HandleMessage", "MessageDecrypt"))
        supplier.add({"arm64": GCM_ARM64, "x86_64": GCM_X86, "riscv64": GCM_RISCV64}[isa]["module"])
    if on_packet:
        if not dispatch:
            raise ValueError("OnMessagePacket needs the authenticated message dispatcher")
        todo.append(f"Requirements.Discv5OnMessagePacket{arch}")
        joint.update(f"{group}.Discv5{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("HandleMessage", "MessageDecrypt", "ChallengeNew", "SendWhoareyou"))
        joint.update(("Reference.Discv5OnMessagePacket", "Reference.Discv5ChallengeNew",
                      "Models.Discv5ChallengeNewARM64", "Models.Discv5ChallengeNewImage"))
        supplier.add({"arm64": GCM_ARM64, "x86_64": GCM_X86, "riscv64": GCM_RISCV64}[isa]["module"])
    if dispatch:
        if not (ping and talk and on_findnode and on_pong and on_nodes):
            raise ValueError("HandleMessage needs all five handler providers")
        todo.append(f"Requirements.Discv5HandleMessage{arch}")
        joint.update(f"{group}.Discv5On{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("Ping", "TalkReq", "FindNode", "Pong", "Nodes"))
        joint.update(("Reference.Discv5HandleMessage", "Proofs.Discv5HandleMessage"))
    if timers:
        if not (request_end and lookup_start):
            raise ValueError("Timers needs both RequestEnd and LookupStart providers")
        todo.append(f"Requirements.Discv5Timers{arch}")
        joint.update(f"{group}.Discv5{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("RequestEnd", "LookupStart"))
    if on_nodes:
        if not request_end:
            raise ValueError("OnNodes needs the RequestEnd and NodesRecord providers")
        todo.append(f"Requirements.Discv5OnNodes{arch}")
        joint.update(f"{group}.Discv5{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("RequestEnd", "NodesRecord", "ENRDecode"))
        native.update(f"Equal.Discv5{name}{arch}" for name in ("MsgField", "ItemUInt", "LoadBE", "RequestMatch"))
        native.add("Proofs.Discv5LoadBE")
    if on_pong:
        if not request_end:
            raise ValueError("OnPong needs the RequestEnd provider")
        todo.append(f"Requirements.Discv5OnPong{arch}")
        joint.update((f"Equal.Discv5RequestEnd{arch}", f"Requirements.Discv5RequestEnd{arch}"))
        native.update(f"Equal.Discv5{name}{arch}" for name in ("MsgField", "ItemUInt", "LoadBE", "RequestMatch"))
        native.add("Proofs.Discv5LoadBE")
    if on_findnode:
        if not pack:
            raise ValueError("OnFindNode needs the NodesPack provider")
        todo.append(f"Requirements.Discv5OnFindNode{arch}")
        joint.update((f"Equal.Discv5NodesPack{arch}", f"Requirements.Discv5NodesPack{arch}"))
        native.update(f"Equal.Discv5{name}{arch}" for name in ("MsgField", "ItemUInt", "LogDistance"))
        native.add("Proofs.Discv5LoadBE")
    if request_end:
        if not lookup:
            raise ValueError("RequestEnd needs the LookupAdvance provider")
        todo.append(f"Requirements.Discv5RequestEnd{arch}")
        native.update(f"Equal.Discv5{name}{arch}" for name in ("NodeFind", "NodeRemove", "CandidateFind"))
    if lookup_start:
        if not lookup:
            raise ValueError("LookupStart needs the LookupAdvance provider")
        todo.append(f"Requirements.Discv5LookupStart{arch}")
        native.add(f"Equal.Discv5CandidateInsert{arch}")
    if lookup_start or request_end:
        joint.update((f"Equal.Discv5LookupAdvance{arch}", f"Requirements.Discv5LookupAdvance{arch}"))
    if lookup:
        if not requests:
            raise ValueError("LookupAdvance needs the RequestStart provider")
        todo.append(f"Requirements.Discv5LookupAdvance{arch}")
        joint.update((f"Equal.Discv5RequestStart{arch}", f"Requirements.Discv5RequestStart{arch}"))
        native.update(f"Equal.Discv5{name}{arch}" for name in ("LookupDistances", "EmitDone"))
    if requests:
        if not message:
            raise ValueError("RequestStart and RequestsResend need the SendMessage provider")
        todo.extend(f"Requirements.Discv5{name}{arch}" for name in ("RequestStart", "RequestsResend"))
        joint.update((f"Equal.Discv5SendMessage{arch}", f"Requirements.Discv5SendMessage{arch}"))
        native.add(f"Equal.Discv5RequestMessage{arch}")
    if pack:
        if not nodes:
            raise ValueError("NodesPack needs the NodesSend provider")
        todo.append(f"Requirements.Discv5NodesPack{arch}")
        joint.update((f"Equal.Discv5NodesSend{arch}", f"Requirements.Discv5NodesSend{arch}"))
    if talk or ping or nodes:
        if not reply:
            raise ValueError("OnTalkReq, OnPing and NodesSend need the Reply provider")
        if talk:
            todo.append(f"Requirements.Discv5OnTalkReq{arch}")
        if nodes:
            todo.append(f"Requirements.Discv5NodesSend{arch}")
            native.update(f"Equal.Discv5{name}{arch}" for name in ("RLPUInt", "ResultRecord"))
        if ping:
            todo.append(f"Requirements.Discv5OnPing{arch}")
            native.update(f"Equal.Discv5{name}{arch}" for name in ("MsgField", "ItemUInt", "RLPUInt"))
            native.add("Proofs.Discv5LoadBE")
        joint.update((f"Equal.Discv5Reply{arch}", f"Requirements.Discv5Reply{arch}"))
        native.update((f"Equal.Discv5ReqidOut{arch}", f"Equal.Discv5RLPBytes{arch}"))
    if reply:
        if not message:
            raise ValueError("Reply needs the SendMessage provider")
        todo.append(f"Requirements.Discv5Reply{arch}")
        joint.update((f"Equal.Discv5SendMessage{arch}", f"Requirements.Discv5SendMessage{arch}"))
        native.update((f"Equal.Discv5MsgFinish{arch}", f"Equal.Discv5RLPHeader{arch}"))
    if message:
        # Expected statements import the trusted callees. The isolated audit
        # separately compiles each candidate proof and checks its exact type.
        todo.append(f"Requirements.Discv5SendMessage{arch}")
        joint.update(f"{group}.Discv5{name}{arch}" for group in ("Equal", "Requirements")
                     for name in ("Random", "PacketEncode", "Reseed"))
        native.update(f"Equal.Discv5{name}{arch}" for name in
                      ("SessionFind", "ByteEqual", "SendPacket", "Action", "Zero"))
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        source = trusted / "lean" / Path(*module.split(".")).with_suffix(".lean")
        imports = re.findall(r"^(?:public )?import ([a-zA-Z0-9_.]+)$", source.read_text(), re.MULTILINE)
        if message and module == "ImportedProofs.Discv5HashX86_64.ObservationCompatibility":
            imports = ["Proofs.Discv5IDVerifyX86DecoderBridge"]
            joint.update(imports)
        graph[module] = imports
        # The checked record provider already supplies the ID and hash
        # bridges. Only rebuild the ENR and record layers that consume
        # the translated scalar reader, plus their caller in this graph.
        record_layers = ("ImportedProofs.Discv5ENRDecode.", "ImportedProofs.Discv5NodesRecord.",
                         "Requirements.Discv5ENRDecode", "Requirements.Discv5NodesRecord",
                         "Equal.Discv5ENRDecode", "Equal.Discv5NodesRecord")
        for name in imports:
            # The record provider also owns the pinned identity, ECDH and HKDF
            # dependencies. Compile their equal roots here against that provider.
            if handshake and name.startswith(("Proofs.Discv5DeriveKeys", "Proofs.Discv5IDVerify",
                                              "Requirements.Discv5DeriveKeys", "Requirements.Discv5IDVerify",
                                              "Reference.Discv5DeriveKeys", "Reference.Discv5IDVerify",
                                              "ImportedProofs.Secp256k1")):
                continue
            if on_nodes and module.startswith(record_layers) and not name.startswith(record_layers):
                continue
            if dispatch and name.startswith("ImportedProofs.Discv5RLPDecode."):
                # The authenticated record provider supplies this pinned bridge.
                continue
            if name.startswith("ImportedProofs.") or name in joint:
                todo.append(name)
            elif name.startswith(("Models.", "Proofs.", "Reference.", "Requirements.", "Equal.")):
                local = trusted / "lean" / Path(*name.split(".")).with_suffix(".lean")
                (native if local.is_file() else supplier).add(name)
            elif name.startswith(("EthLib.Base.Proofs.", "EthLib.Cryptography.Proofs.")):
                supplier.add(name)
    graph_reach = {}
    cache_root = str(trusted.resolve())

    def local_deps(name):
        if message and name == "ImportedProofs.Discv5HashX86_64.ObservationCompatibility":
            return ["Proofs.Discv5IDVerifyX86DecoderBridge"]
        key = (cache_root, name)
        deps = _ENCODE_IMPORT_CACHE.get(key)
        if deps is not None:
            return deps
        path = trusted / "lean" / Path(*name.split(".")).with_suffix(".lean")
        deps = (re.findall(r"^(?:public )?import ([a-zA-Z0-9_.]+)$", path.read_text(), re.MULTILINE)
                if path.is_file() else [])
        _ENCODE_IMPORT_CACHE[key] = deps
        return deps

    def reachable_in_graph(name, visiting=()):
        cached = graph_reach.get(name)
        if cached is not None:
            return cached
        if name in visiting:
            return frozenset()
        acc = {name} if name in graph else set()
        next_visiting = (*visiting, name)
        for child in local_deps(name):
            if child in graph:
                acc.add(child)
            else:
                acc.update(reachable_in_graph(child, next_visiting))
        result = frozenset(acc)
        graph_reach[name] = result
        return result

    for module, direct in list(graph.items()):
        extra = set()
        for dep in direct:
            if dep not in graph:
                extra.update(reachable_in_graph(dep))
        extra.discard(module)
        if extra:
            graph[module] = list(dict.fromkeys([*direct, *sorted(extra)]))
    return native, supplier, graph


def include_record_provider(mixed, record_path, isa):
    """Join a checked ENR provider to the encoder in a fresh build directory.

    Keep the decoder's digest, identity namespace, RLP and routing dependencies.
    The Packet scalar translations and the combined caller graph are compiled
    afterwards. The candidate audits and fresh replay use this same directory.
    """
    record = Path(record_path.split(":", 1)[0])
    arch = isa.upper()
    required = (f"Requirements/Discv5NodesRecord{arch}.olean",
                f"Equal/Discv5ENRDecode{arch}.olean", "EthLib/Cryptography/Hash/Keccak.olean")
    if not all((record / name).is_file() for name in required):
        raise ValueError(f"incomplete authenticated record provider for {isa}")
    prefer = {"EthLib.Cryptography.Hash.Keccak", "Reference.Discv5ENRDecodeEthLib",
              "Reference.Discv5NodeAddProvenance", "Proofs.Discv5OnAddNodeRouting",
              "Proofs.Discv5OnAddNodeProvenance", f"Equal.Discv5NodeAdd{arch}"}
    for artifact in record.rglob("*.olean"):
        relative = artifact.relative_to(record)
        if relative.parts and relative.parts[0] == "EthLibPacket":
            continue
        target = mixed / relative
        name = ".".join(relative.with_suffix("").parts)
        if target.is_file() and name not in prefer:
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        for previous in (*target.parent.glob(target.name + ".*"), target.with_suffix(".ir")):
            previous.unlink(missing_ok=True)
        for part in (artifact, *artifact.parent.glob(artifact.name + ".*"), artifact.with_suffix(".ir")):
            if part.is_file():
                link_or_copy(part, target.parent / part.name)


def build_ctr_overlay(trusted, claims, lean, lean_path, image, docker, selected_source=None, *,
                      message=False, reply=False, talk=False, ping=False, nodes=False, pack=False, requests=False, lookup=False, lookup_start=False, request_end=False, on_findnode=False, on_pong=False, record_path=None, timers=False, dispatch=False, on_packet=False, handshake=False, crypto_seed=None):
    """Build one native CTR proof beside the sealed EthLib Packet provider."""
    isa = claims[0]["isa"]
    encoder = len(claims) == 1 and imported_call(claims[0]) == ENCODE[isa]
    supported = ((ENCODE[isa],) if encoder else
                 {"arm64": (CTR_ARM64, CTR_PACKET_ARM64), "x86_64": (CTR_X86, CTR_PACKET_X86)}[isa])
    specifications = [imported_call(claim) for claim in claims]
    if any(claim["isa"] != isa for claim in claims) or any(spec not in supported for spec in specifications):
        raise ValueError("unexpected claim in the CTR proof environment")
    spec = import_leaves(supported[0])[0]
    arm_packet_decode = CTR_PACKET_ARM64 in specifications
    x86_packet_decode = CTR_PACKET_X86 in specifications
    packet_decode = arm_packet_decode or x86_packet_decode
    native = ({"arm64": SEND_WHOAREYOU, "x86_64": SEND_WHOAREYOU_X86,
               "riscv64": SEND_WHOAREYOU_RISCV64["COMMON"]}[isa] if encoder else ctr_helper(spec))
    root = Path(tempfile.mkdtemp(prefix="ctr-equal-", dir=trusted / ".lake"))
    crypto = root / "crypto"
    crypto.mkdir()
    git(crypto, "init", "-q")
    location = selected_source or "https://github.com/bitminetech/asm-crypto.git"
    git(crypto, "fetch", "--quiet", "--depth", "1", str(location), spec["revision"])
    git(crypto, "checkout", "--quiet", "--detach", "FETCH_HEAD")
    git(crypto, "fetch", "--quiet", "--depth", "1", str(location), SHA256_ARM64["revision"])
    git(crypto, "submodule", "update", "--init", "--depth", "1",
        "lean/Imports/arm64", "lean/Imports/sail-riscv-lean")
    if isa == "riscv64":
        RESEED_RISCV64["pinned_source"](crypto, trusted, git)
    native["check_crypto_source"](crypto)
    pinned_source(crypto, trusted, spec, native_pin=crypto)
    seed_crypto_lake(crypto_seed, crypto, allow_keccak=True, allow_byteorder=True)

    if encoder:
        _, supplier, graph = encode_plan(trusted, isa, message=message, reply=reply, talk=talk, ping=ping, nodes=nodes,
                                         pack=pack, requests=requests, lookup=lookup, lookup_start=lookup_start, request_end=request_end,
                                         on_findnode=on_findnode, on_pong=on_pong, on_nodes=record_path is not None,
                                         timers=timers, dispatch=dispatch, on_packet=on_packet, handshake=handshake)
        if message:
            sha = check_message_sha(crypto, isa)
            supplier.add(sha["module"])
        modules = tuple(sorted(supplier | {leaf["module"] for leaf in import_leaves(supported[0])}))
    elif spec == CTR_ARM64:
        modules = (spec["module"], "Proofs.AES128CTR.ARM64PlatformFrame", SHA256_ARM64["module"],
                   "Proofs.ARM64.ImportedLinearFetch", "Proofs.HMACSHA256.ARM64FrameTrace")
        if arm_packet_decode:
            MESSAGE_DECRYPT["check_crypto_source"](crypto)
            modules += (
                GCM_ARM64["module"], "Proofs.AES128CTR.ARM64Scheduling",
                "Proofs.AES128CTR.ARM64TraceFrames", "Proofs.ARM64.ImportedLoadedWords",
                "Proofs.ARM64.LinkedExecution", "Proofs.HMACSHA256.ARM64Return",
                "Proofs.SHA512Blocks.ARM64PermissionReplay", "Proofs.Poly1305.ARM64Replay",
            )
    else:
        modules = (spec["module"], SHA256_X86["module"], "Proofs.HMACSHA256.ARM64FrameTrace")
        if packet_decode:
            modules += ("Proofs.AES128CTR.X86PlatformFrame",)
    if isa == "x86_64":
        for repo in (trusted, crypto):
            packages = json.loads((repo / "lake-manifest.json").read_text())["packages"]
            pins = [row for row in packages if row["name"] == "x86lean"]
            if (len(pins) != 1 or pins[0]["url"] != "https://github.com/jyh/x86lean"
                or pins[0]["rev"] != "2a32a6ec0b5ddfe625f3720ac647082830390917"):
                raise ValueError("CTR and DiscV5 require the same pinned x86 semantics")
    subprocess.run(["lake", "build", *(f"+{module}:olean" for module in modules)], cwd=crypto, check=True)
    if encoder and isa == "riscv64":
        RESEED_RISCV64["pinned_sail"](crypto, trusted, git)
    upstream = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=crypto, text=True).strip()
    mixed = root / "mixed"
    local = trusted / ".lake/build/lib/lean"
    imported = crypto / ".lake/build/lib/lean"
    overlaps = {"Proofs.Baseline", "EthLib.Base.Bytes", "EthLib.Base.ByteOrder"}
    ordinary_keccak = Path("EthLib/Cryptography/Hash/Keccak.olean")
    for artifact in imported.rglob("*.olean"):
        relative = artifact.relative_to(imported)
        module = ".".join(relative.with_suffix("").parts)
        if ((local / relative).is_file() and relative != ordinary_keccak
            and module not in overlaps and not module.startswith(("Arm64.", "LeanRV64D."))):
            raise ValueError(f"overlapping module providers for {module}")

    # The ordinary Keccak declarations are from a different pinned source.
    # Keep those objects in the mixed library. The native theorem and ordinary
    # callee closure checks below reject any changed declaration they use.
    if not (local / ordinary_keccak).is_file():
        raise ValueError("missing pinned ordinary Keccak provider")

    def exclude_keccak(directory, names):
        if Path(directory) == imported / ordinary_keccak.parent:
            return [name for name in names if name == ordinary_keccak.name or name.startswith("Keccak.olean.")]
        return []

    shutil.copytree(local, mixed, copy_function=link_or_copy)
    # The joint x86 random/encoder bridge imports the supplier's decoder
    # and its Keccak observations. Ordinary callees are compared below.
    use_supplier = encoder and message and isa == "x86_64"
    shutil.copytree(imported, mixed, dirs_exist_ok=True, ignore=None if use_supplier else exclude_keccak,
                    copy_function=link_or_copy)

    for name, library, revision in (
        ("Sail", "Sail", "079463134b9c50450b8393e1566a09fc492a34d9"),
        ("x86lean", "X86", "2a32a6ec0b5ddfe625f3720ac647082830390917"),
    ):
        if name == "x86lean" and isa != "x86_64":
            continue
        for repo in (trusted, crypto):
            package = repo / ".lake/packages" / name
            if name == "Sail" and not package.is_dir():
                continue
            if (git(package, "rev-parse", "HEAD") != revision
                or git(package, "status", "--porcelain", "--untracked-files=all")):
                raise ValueError(f"mixed {name} semantics do not come from the clean pinned source")
            package_lib = package / ".lake/build/lib/lean"
            artifacts = package_lib / library
            if artifacts.is_dir():
                shutil.copytree(artifacts, mixed / library, dirs_exist_ok=True, copy_function=link_or_copy)
                for top in package_lib.glob(f"{library}.*"):
                    if top.is_file():
                        link_or_copy(top, mixed / top.name)

    if record_path is not None:
        if not encoder:
            raise ValueError("a record provider requires the packet encoder")
        include_record_provider(mixed, record_path, isa)

    packet = root / "packet"
    namespaced_packet = root / "packet-namespaced"
    toolchain = lean.parent.parent
    command = docker(image, trusted, ((trusted, "ro"), (toolchain, "ro"), (root, "rw")), stack_bytes=512 * 1024 ** 2)
    subprocess.run(command + ["python3", "-I", "tests/runner/build_ethlib_packet_provider.py",
                              "--lean", str(lean), "--out", str(packet)], check=True)
    subprocess.run(command + ["python3", "-I", "tests/runner/build_ethlib_packet_provider.py",
                              "--lean", str(lean), "--out", str(namespaced_packet), "--namespaced"], check=True)
    shutil.copytree(namespaced_packet / "EthLibPacket", mixed / "EthLibPacket", copy_function=link_or_copy)

    local_baseline = (trusted / "lean/Proofs/Baseline.lean").read_text()
    if not local_baseline.startswith("import Init\n"):
        raise ValueError("unexpected local baseline import header")
    generated = mixed / "Proofs/Baseline.lean"
    generated.unlink(missing_ok=True)
    generated.write_text((crypto / "lean/Proofs/Baseline.lean").read_text() + "\n" +
                         local_baseline.removeprefix("import Init\n"))
    unlink_lean_outputs(generated.with_suffix(".olean"))

    path = f"{mixed}:{lean_path}:{upstream}"
    if record_path is not None:
        path += ":" + record_path
    lean_command = command + ["env", "LEAN_NUM_THREADS=1", f"LEAN_PATH={path}", f"PATH={lean.parent}:/usr/bin:/bin",
                              str(lean), "-DwarningAsError=true", "--tstack=400000"]
    subprocess.run(lean_command + ["-R", str(mixed), "-o", str(generated.with_suffix(".olean")),
                                   str(generated)], check=True)
    if encoder:
        if reply or ping or on_findnode or on_pong or record_path is not None:
            translated = root / "reply-scalar"
            relative = reply_scalar_source(trusted, translated)
            reply_out = (mixed / relative).with_suffix(".olean")
            unlink_lean_outputs(reply_out)
            subprocess.run(lean_command + ["-R", str(translated), "-o", str(reply_out),
                                           str(translated / relative)], check=True)
        for enabled, directory, prepare in (
                (ping or on_findnode or on_pong or record_path is not None, "ping-load-be", ping_load_be_sources),
                (lookup or on_findnode, "lookup-distance", lookup_distance_sources),
                (use_supplier and record_path is None, "routing-keccak", routing_keccak_sources)):
            if not enabled:
                continue
            translated = root / directory
            for relative in prepare(trusted, translated):
                output = (mixed / relative).with_suffix(".olean")
                output.parent.mkdir(parents=True, exist_ok=True)
                unlink_lean_outputs(output)
                subprocess.run(lean_command + ["-R", str(translated), "-o", str(output),
                                               str(translated / relative)], check=True)
        # Compile the sealed bridge in dependency order. The only candidate
        # source here is compiled later by check_theorem in a separate directory.
        def compile_encoder(module):
            relative = Path(*module.split(".")).with_suffix(".lean")
            source = trusted / "lean" / relative
            output = (mixed / relative).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            unlink_lean_outputs(output)
            source_root = trusted / "lean"
            if module == "ImportedProofs.Discv5HashX86_64.ObservationCompatibility":
                bridge, = graph[module]
                original = source_root / Path(*bridge.split(".")).with_suffix(".lean")
                source = legacy_decoder_source(root, source, relative, bridge, original)
                source_root = root / "adapted"
            enc_cmd = command + ["env", f"LEAN_NUM_THREADS={_batch_threads()}", f"LEAN_PATH={path}",
                                 f"PATH={lean.parent}:/usr/bin:/bin",
                                 str(lean), "-DwarningAsError=true", "--tstack=400000"]
            subprocess.run(enc_cmd + ["-R", str(source_root), "-o", str(output), str(source)],
                           check=True)

        build_decoder_batch(graph, graph, compile_encoder)
        consumer = claims[0]["expectedModule"]
        encoder_checks = [
            lean_command + ["--run", "tests/runner/lean/CheckEthLibPacketProvider.lean",
                            "--namespaced", str(packet), path, consumer],
        ]
        for leaf in import_leaves(specifications[0]):
            encoder_checks.append(lean_command + ["--run", "tests/runner/lean/CheckImportedOverlay.lean",
                                                  lean_path, upstream, path, leaf["module"],
                                                  leaf.get("checkedRoot", leaf["theorem"]),
                                                  leaf["requirements"], consumer])
        consumers = [name for name, enabled in (
            ("OnTalkReq", talk), ("OnPing", ping), ("NodesSend", nodes), ("NodesPack", pack),
            ("RequestStart", requests), ("RequestsResend", requests), ("LookupAdvance", lookup),
            ("LookupStart", lookup_start), ("RequestEnd", request_end), ("OnFindNode", on_findnode),
            ("OnPong", on_pong), ("Timers", timers), ("HandleMessage", dispatch),
            ("OnMessagePacket", on_packet), ("OnHandshake", handshake), ("OnNodes", record_path is not None)) if enabled]
        for consumer_name, enabled in (("OnMessagePacket", on_packet), ("OnHandshake", handshake)):
            if not enabled:
                continue
            opener = {"arm64": GCM_ARM64, "x86_64": GCM_X86, "riscv64": GCM_RISCV64}[isa]
            if opener["revision"] != spec["revision"]:
                raise ValueError("packet open and seal require one pinned supplier")
            encoder_checks.append(lean_command + ["--run", "tests/runner/lean/CheckImportedOverlay.lean",
                                                  lean_path, upstream, path, opener["module"],
                                                  opener.get("checkedRoot", opener["theorem"]), opener["requirements"],
                                                  f"Requirements.Discv5{consumer_name}{isa.upper()}"])
        if message and not consumers:
            consumers.append("Reply" if reply else "SendMessage")
        if consumers:
            senders = [f"Requirements.Discv5{name}{isa.upper()}" for name in consumers]
            encoder_checks.append(lean_command + ["--run", "tests/runner/lean/CheckEthLibPacketProvider.lean",
                                                  "--namespaced", str(packet), path, *senders])
            encoder_checks.append(lean_command + ["--run", "tests/runner/lean/CheckImportedOverlay.lean",
                                                  lean_path, upstream, path, sha["module"],
                                                  sha.get("checkedRoot", sha["theorem"]), sha["requirements"],
                                                  *senders])
        encoder_checks.append(lean_command + ["--run", "tests/runner/lean/CheckCtrOrdinaryCallees.lean",
                                              lean_path, path, isa,
                                              *(["--on-nodes"] if record_path is not None else []),
                                              *(["--on-pong"] if on_pong else []),
                                              *(["--on-findnode"] if on_findnode else []),
                                              *(["--request-end"] if request_end else []),
                                              *(["--lookup-start"] if lookup_start else []),
                                              *(["--lookup"] if lookup else []),
                                              *(["--requests"] if requests else []),
                                              *(["--nodes"] if nodes else []),
                                              "--ping" if ping else "--talk" if talk or nodes else "--reply" if reply else
                                              "--send-message" if message else "--packet-encode"])
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda cmd: subprocess.run(cmd, check=True), encoder_checks))
        return crypto, path

    built = set()
    parser = trusted / "tests/runner/lean/EqualImports.lean"
    load_be_modules = {
        "Reference.Discv5LoadBE", "Models.Discv5LoadBE", "Proofs.Discv5LoadBE",
        "Requirements.Discv5LoadBEARM64", "Proofs.Discv5LoadBEARM64",
        "Equal.Discv5LoadBEARM64",
    } if arm_packet_decode else set()
    if x86_packet_decode:
        load_be_modules.update((
            "Reference.Discv5LoadBE", "Models.Discv5LoadBE", "Proofs.Discv5LoadBE",
            "Requirements.Discv5LoadBEX86_64", "Proofs.Discv5LoadBEX86_64",
            "Equal.Discv5LoadBEX86_64",
        ))
    load_be_references = {
        "Reference.Discv5LoadBE", "Proofs.Discv5LoadBE",
        "ImportedProofs.Discv5PacketDecode.ARM64.AuthChallenge",
        "ImportedProofs.Discv5PacketDecode.X86_64.AuthSequence",
    }
    translated = root / "translated"
    if packet_decode:
        byte_order = "EthLib/Base/ByteOrder.lean"
        imports = trusted / "lean/Imports"
        ordinary_source = (imports / "ethlib" / byte_order).read_bytes()
        packet_source = (imports / "ethlib-packet" / byte_order).read_bytes()
        if ordinary_source != packet_source:
            raise ValueError("Packet and ordinary LoadBE require the same pinned ByteOrder source")

    def packet_reference(module):
        return packet_decode and re.fullmatch(r"Reference\.Discv5PacketDecode(?:Auth|Bounds|Layout|Prefix|Upstream)?", module)

    local_graph = {}

    def collect_ctr_graph(roots):
        frontier = list(roots)
        while frontier:
            wave = []
            next_batch = []
            for module in frontier:
                if module in local_graph:
                    continue
                if (not re.fullmatch(r"(?:ImportedProofs|Requirements)\.[A-Za-z0-9_.]+", module)
                    and not packet_reference(module) and module not in load_be_modules):
                    raise ValueError(f"unsupported local imported-proof module {module}")
                relative = Path(*module.split(".")).with_suffix(".lean")
                source = trusted / "lean" / relative
                key = (str(lean), str(source.resolve()))
                if key not in _IMPORT_CACHE:
                    wave.append((key, source))
                next_batch.append((module, key))
            for i in range(0, len(wave), 300):
                chunk = wave[i:i + 300]
                out = subprocess.check_output(
                    [str(lean), "--run", str(parser), "--grouped", *(str(s) for _, s in chunk)],
                    cwd=trusted, text=True).splitlines()
                cur_key = None
                by_path = {str(s): k for k, s in chunk}
                for line in out:
                    if line.startswith("FILE\t"):
                        cur_key = by_path[line[5:]]
                        _IMPORT_CACHE[cur_key] = []
                    elif cur_key is not None:
                        _IMPORT_CACHE[cur_key].append(line)
            next_frontier = []
            for module, key in next_batch:
                if module in local_graph:
                    continue
                deps = [dep for dep in _IMPORT_CACHE.get(key, ())
                        if (dep.startswith(("ImportedProofs.", "Requirements."))
                            or packet_reference(dep) or dep in load_be_modules)]
                local_graph[module] = deps
                for dep in deps:
                    if dep not in local_graph:
                        next_frontier.append(dep)
            frontier = next_frontier

    def compile_ctr_one(module):
        relative = Path(*module.split(".")).with_suffix(".lean")
        source = trusted / "lean" / relative
        source_root = trusted / "lean"
        if packet_decode and module in load_be_references:
            source_root = translated
            isolated = source_root / relative
            isolated.parent.mkdir(parents=True, exist_ok=True)
            isolated.write_text(source.read_text().replace(
                "EthLib.Base.ByteOrder", "EthLibPacket.Base.ByteOrder"))
            source = isolated
        output = (mixed / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        unlink_lean_outputs(output)
        ctr_cmd = command + ["env", f"LEAN_NUM_THREADS={_batch_threads()}", f"LEAN_PATH={path}",
                             f"PATH={lean.parent}:/usr/bin:/bin",
                             str(lean), "-DwarningAsError=true", "--tstack=400000"]
        subprocess.run(ctr_cmd + ["-R", str(source_root), "-o", str(output), str(source)], check=True)

    consumers = sorted(claim["expectedModule"] for claim in claims)
    ctr_roots = []
    for claim in claims:
        ctr_roots.append(claim["expectedModule"])
        ctr_roots.extend(claim.get("supportModules", []))
    if packet_decode:
        ctr_roots.append("Reference.Discv5PacketDecodeUpstream")
    collect_ctr_graph(ctr_roots)
    build_decoder_batch(list(local_graph), local_graph, compile_ctr_one)
    subprocess.run(lean_command + ["--run", "tests/runner/lean/CheckEthLibPacketProvider.lean",
                                   "--namespaced", str(packet), path, *consumers], check=True)
    subprocess.run(lean_command + ["--run", "tests/runner/lean/CheckImportedOverlay.lean",
                                   lean_path, upstream, path, spec["module"], spec["theorem"],
                                   spec["requirements"], *consumers], check=True)
    subprocess.run(lean_command + ["--run", "tests/runner/lean/CheckCtrOrdinaryCallees.lean",
                                   lean_path, path, isa, *(["--load-be"] if packet_decode else [])], check=True)
    return crypto, path
