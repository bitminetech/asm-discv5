#!/usr/bin/env bash
set -euo pipefail

if (($# != 2)); then
    printf 'Usage: %s SUPPLIER_CHECKOUT FRESH_BUILD_DIRECTORY\n' "$0" >&2
    exit 2
fi

repo=$(cd "$(dirname "$0")/../.." && pwd)
supplier=$(cd "$1" && pwd)
mkdir "$2"
build=$(cd "$2" && pwd)
supplier_revision=8d5954e13d12a42427acdfe4004679ca1c569168
test "$(git -C "$supplier" rev-parse HEAD)" = "$supplier_revision"
test -z "$(git -C "$supplier" status --porcelain --untracked-files=all)"

lean_bin=$(command -v lean)
test "$(cd "$supplier" && cat lean-toolchain)" = "$(cat "$repo/lean-toolchain")"
export LEAN_PATH
LEAN_PATH="$build:$(cd "$supplier" && lake env printenv LEAN_PATH)"
module_prefix=ImportedProofs/Secp256k1LiftX
modules=(
    Reference Arithmetic Prime Curve
    ARM64/Code ARM64/LocalReplay ARM64/Entry ARM64/Exit ARM64/Children
    ARM64/Arguments ARM64/Coordinate ARM64/LeafReplay ARM64/Publish
    ARM64/RejectTag ARM64/RejectRange ARM64/RootCheck ARM64/Parity ARM64/LocalStores
    ARM64/CallStage ARM64/ChildTransport ARM64/PowerStage ARM64/Admission ARM64/StartBody
    ARM64/PowerValue ARM64/PowerGeometry ARM64/PowerAdmission
    ARM64/RootPath ARM64/PublishPath ARM64/FieldResources ARM64/RhsPath
    ARM64/EntryResources ARM64/ComputePowerPath ARM64/SquarePath ARM64/SavedFrame ARM64/CheckPath
    ARM64/LocalAssign ARM64/DecodeParity ARM64/CorrectSign ARM64/SuccessPath ARM64/FirstReturn
    ARM64/WrapperView ARM64/ScheduledReturn ARM64/Platform ARM64/PeerTrace ARM64/Determinism
    ARM64/PublicExit ARM64/PublicEntry ARM64/PublicRejectTag ARM64/PublicCoordinate ARM64/PublicRejectRange
    ARM64/PublicCalls ARM64/PublicRadicand ARM64/PublicBody ARM64/PublicSquareGate
    ARM64/PublicSuccess ARM64/PublicReturn ARM64/Requirements ARM64/StackTrace ARM64/StackBound ARM64/Baseline
    RISCV64/Code RISCV64/Tag RISCV64/Coordinate X86_64/Code X86_64/Tag X86_64/Coordinate
)

# Existing discv5 proof dependencies of the shared permission transport.
shared=(
    Proofs/Baseline
    Models/Discv5MessageDecryptImage ImportedProofs/Discv5MessageDecrypt/ARM64/Code
    Models/Discv5CopyImage Models/Discv5ZeroARM64 Models/Discv5CopyARM64 Proofs/Discv5CopyARM64
    Models/Discv5StoreBEImage Models/Discv5StoreBEARM64 Reference/Discv5StoreBE
    Proofs/Discv5StoreBE Proofs/Discv5StoreBEARM64 Proofs/Discv5StoreBEARM64Replay
    Proofs/Discv5StoreBEARM64Contract Proofs/Discv5ZeroARM64Memory Proofs/Discv5CopyARM64Memory
    Proofs/Discv5CopyARM64Replay Proofs/Discv5CopyARM64Trace Reference/Discv5Copy
    Requirements/Discv5CopyARM64 Proofs/Discv5CopyARM64Concurrency Proofs/Discv5ZeroARM64Trace
    Equal/Discv5CopyARM64 ImportedProofs/Discv5MessageDecrypt/ARM64/Link
    ImportedProofs/Discv5MessageDecrypt/ARM64/PermissionView ImportedProofs/Discv5ARM64PeerMemory
    ImportedProofs/Discv5MessageDecrypt/ARM64/Schedule
    ImportedProofs/Discv5MessageDecrypt/ARM64/PermissionReplay
    Reference/Discv5MessageDecrypt ImportedProofs/Discv5MessageDecrypt/Reference
    ImportedProofs/Discv5MessageDecrypt/ARM64/OpenEntry
)
local_stems=("${shared[@]}" "${modules[@]/#/$module_prefix/}")
# Lean selects the first library root by namespace. Populate the build overlay
# with read-only supplier objects while reserving the local module outputs.
python3 - "$supplier" "$build" "${local_stems[@]}" <<'PYTHON'
from pathlib import Path
import sys

supplier, build = map(Path, sys.argv[1:3])
objects = supplier / ".lake/build/lib/lean"
local_stems = set(sys.argv[3:])
for source in sorted([*objects.rglob("*.olean*"), *objects.rglob("*.ir")]):
    if not source.is_file():
        continue
    relative = source.relative_to(objects)
    stem = str(relative).split(".olean", 1)[0].removesuffix(".ir")
    if stem in local_stems:
        continue
    target = build / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.symlink_to(source)
PYTHON

# The registered mixed verifier combines the two disjoint Baseline namespaces.
# Preserve that provider shape while rebuilding both declarations in this run.
baseline_source="$build/Proofs/Baseline.lean"
{
    cat "$supplier/lean/Proofs/Baseline.lean"
    printf '\n'
    test "$(head -1 "$repo/lean/Proofs/Baseline.lean")" = "import Init"
    tail -n +2 "$repo/lean/Proofs/Baseline.lean"
} > "$baseline_source"

for stem in "${local_stems[@]}"; do
    mkdir -p "$build/$(dirname "$stem")"
    source="$repo/lean/$stem.lean"
    source_root=$repo/lean
    if [[ "$stem" == Proofs/Baseline ]]; then
        source=$baseline_source
        source_root=$build
    fi
    "$lean_bin" --tstack=400000 --root="$source_root" -DwarningAsError=true \
        -o "$build/$stem.olean" "$source"
    printf 'SOURCE PASS %s\n' "$stem"
done

"$lean_bin" --tstack=400000 -DwarningAsError=true "$repo/tests/runner/lean/CheckImportedSecp256k1LiftXAxioms.lean"

# Kernel replay runs on the process stack when Lean evaluates a --run entry.
# Give it the same stack allowance as the source elaboration workers.
ulimit -s 400000
theorem_prefix=Discv5.Imported.Secp256k1LiftX
module_namespace=${module_prefix//\//.}
"$lean_bin" --tstack=400000 --run "$repo/tests/runner/lean/ReplayEqual.lean" \
    "$module_namespace.Arithmetic" "$theorem_prefix.choose_y" \
    "$module_namespace.Curve" "$theorem_prefix.liftable_iff" \
    "$module_namespace.Curve" "$theorem_prefix.successful_point" \
    "$module_namespace.ARM64.RejectTag" "$theorem_prefix.ARM64.invalid_tag_replay" \
    "$module_namespace.ARM64.RejectRange" "$theorem_prefix.ARM64.invalid_range_replay" \
    "$module_namespace.ARM64.LeafReplay" "$theorem_prefix.ARM64.multiply_replay" \
    "$module_namespace.ARM64.LeafReplay" "$theorem_prefix.ARM64.addition_replay" \
    "$module_namespace.ARM64.LeafReplay" "$theorem_prefix.ARM64.subtraction_replay" \
    "$module_namespace.ARM64.Children" "$theorem_prefix.ARM64.power_replay" \
    "$module_namespace.ARM64.Publish" "$theorem_prefix.ARM64.publish_effect" \
    "$module_namespace.ARM64.RootCheck" "$theorem_prefix.ARM64.square_gate" \
    "$module_namespace.ARM64.Parity" "$theorem_prefix.ARM64.parity_branch" \
    "$module_namespace.ARM64.LocalStores" "$theorem_prefix.ARM64.LocalStore.effect" \
    "$module_namespace.ARM64.CallStage" "$theorem_prefix.ARM64.Call.field_stage" \
    "$module_namespace.ARM64.PowerStage" "$theorem_prefix.ARM64.power_stage" \
    "$module_namespace.ARM64.PowerStage" "$theorem_prefix.ARM64.power_child_schedule" \
    "$module_namespace.ARM64.Parity" "$theorem_prefix.ARM64.parity_path" \
    "$module_namespace.ARM64.LocalStores" "$theorem_prefix.ARM64.LocalStore.replay" \
    "$module_namespace.ARM64.Admission" "$theorem_prefix.ARM64.invalid_range_from_entry" \
    "$module_namespace.ARM64.StartBody" "$theorem_prefix.ARM64.start_body" \
    "$module_namespace.ARM64.PowerValue" "$theorem_prefix.ARM64.power_candidate" \
    "$module_namespace.ARM64.PowerValue" "$theorem_prefix.ARM64.power_keeps_wrapper_registers" \
    "$module_namespace.ARM64.PowerGeometry" "$theorem_prefix.ARM64.power_geometry" \
    "$module_namespace.ARM64.PowerGeometry" "$theorem_prefix.ARM64.PowerGeometry.loans" \
    "$module_namespace.ARM64.PowerAdmission" "$theorem_prefix.ARM64.PowerResources.scheduled_candidate" \
    "$module_namespace.ARM64.RootPath" "$theorem_prefix.ARM64.square_matches_reference" \
    "$module_namespace.ARM64.RootPath" "$theorem_prefix.ARM64.nonsquare_suffix" \
    "$module_namespace.ARM64.PublishPath" "$theorem_prefix.ARM64.publish_suffix" \
    "$module_namespace.ARM64.PublishPath" "$theorem_prefix.ARM64.PublishedReturn.coordinates" \
    "$module_namespace.ARM64.RhsPath" "$theorem_prefix.ARM64.radicand_path" \
    "$module_namespace.ARM64.CheckPath" "$theorem_prefix.ARM64.rejected_lift" \
    "$module_namespace.ARM64.SuccessPath" "$theorem_prefix.ARM64.accepted_lift" \
    "$module_namespace.ARM64.FirstReturn" "$theorem_prefix.ARM64.serial_first_return" \
    "$module_namespace.ARM64.ScheduledReturn" "$theorem_prefix.ARM64.scheduled_first_return" \
    "$module_namespace.ARM64.Platform" "$theorem_prefix.ARM64.first_return_abi" \
    "$module_namespace.ARM64.PeerTrace" "$theorem_prefix.ARM64.peer_independent_trace" \
    "$module_namespace.ARM64.Determinism" "$theorem_prefix.ARM64.first_return_contract" \
    "$module_namespace.ARM64.PublicEntry" "$theorem_prefix.ARM64.WrapperPublic.tag_events" \
    "$module_namespace.ARM64.PublicRejectTag" "$theorem_prefix.ARM64.WrapperPublic.rejected_tag_schedule" \
    "$module_namespace.ARM64.PublicRejectRange" "$theorem_prefix.ARM64.WrapperPublic.rejected_range_schedule" \
    "$module_namespace.ARM64.PublicBody" "$theorem_prefix.ARM64.WrapperPublic.checked_events" \
    "$module_namespace.ARM64.PublicSquareGate" "$theorem_prefix.ARM64.WrapperPublic.nonsquare_schedule" \
    "$module_namespace.ARM64.PublicReturn" "$theorem_prefix.ARM64.WrapperPublic.first_return_trace" \
    "$module_namespace.ARM64.Baseline" "$theorem_prefix.ARM64.baseline" \
    "$module_namespace.RISCV64.Code" "$theorem_prefix.RISCV64.linked_layout" \
    "$module_namespace.RISCV64.Tag" "$theorem_prefix.RISCV64.tag_code_matches" \
    "$module_namespace.RISCV64.Tag" "$theorem_prefix.RISCV64.tag_dispatch" \
    "$module_namespace.RISCV64.Coordinate" "$theorem_prefix.RISCV64.coordinate_code_matches" \
    "$module_namespace.RISCV64.Coordinate" "$theorem_prefix.RISCV64.coordinate_dispatch" \
    "$module_namespace.X86_64.Code" "$theorem_prefix.X86_64.linked_layout" \
    "$module_namespace.X86_64.Tag" "$theorem_prefix.X86_64.tag_code_matches" \
    "$module_namespace.X86_64.Tag" "$theorem_prefix.X86_64.tag_dispatch" \
    "$module_namespace.X86_64.Coordinate" "$theorem_prefix.X86_64.coordinate_code_matches" \
    "$module_namespace.X86_64.Coordinate" "$theorem_prefix.X86_64.coordinate_dispatch"
