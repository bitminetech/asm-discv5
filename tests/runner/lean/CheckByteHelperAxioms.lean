import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Discv5.Model.ByteEqual.scan_result,
    ``Discv5.Model.ByteEqual.scan_read_footprint,
    ``Discv5.Model.ByteEqual.scan_reads_depend_only_on_addresses_and_count,
    ``Discv5.Model.ByteEqual.scan_reads_fit_u64,
    ``Discv5.Model.ByteEqual.ARM64.decode_image,
    ``Discv5.Model.ByteEqual.ARM64.body_effect,
    ``Discv5.Model.ByteEqual.ARM64.finish_effect,
    ``Discv5.Model.ByteEqual.ARM64.executeCall_effect,
    ``Discv5.Model.ByteEqual.ARM64.step_instruction,
    ``Discv5.Model.ByteEqual.ARM64.replay,
    ``Discv5.Model.ByteEqual.ARM64.completedReplay_correct,
    ``Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint,
    ``Discv5.Model.ByteEqual.ARM64.callTrace_length,
    ``Discv5.Model.ByteEqual.ARM64.Replay.completed_unique,
    ``Discv5.Model.ByteEqual.X86_64.decode_image,
    ``Discv5.Model.ByteEqual.X86_64.offsets_cover_image,
    ``Discv5.Model.ByteEqual.X86_64.executeCall_effect,
    ``Discv5.Model.ByteEqual.X86_64.fetch_instruction,
    ``Discv5.Model.ByteEqual.X86_64.replay_returns,
    ``Discv5.Model.ByteEqual.X86_64.Replay.completed_unique,
    ``Discv5.Model.ByteEqual.X86_64.callSites_length,
    ``Discv5.LoadBE.accumulate_matches_reference,
    ``Discv5.LoadBE.ARM64.decode_image,
    ``Discv5.LoadBE.ARM64.replay,
    ``Discv5.LoadBE.ARM64.replay_deterministic,
    ``Discv5.LoadBE.ARM64.ObservedStep.sameMemoryAndStack,
    ``Discv5.LoadBE.ARM64.callable,
    ``Discv5.LoadBE.ARM64.public_trace,
    ``Discv5.LoadBE.RISCV64.image_bytes,
    ``Discv5.LoadBE.RISCV64.decode_linked,
    ``Discv5.LoadBE.RISCV64.compressed_expansion,
    ``Discv5.LoadBE.RISCV64.execute_load_byte,
    ``Discv5.LoadBE.X86_64.image_decode,
    ``Discv5.LoadBE.X86_64.replay,
    ``Discv5.LoadBE.X86_64.replay_deterministic,
    ``Discv5.LoadBE.X86_64.callTrace_length,
    ``Discv5.StoreBE.initial_count,
    ``Discv5.StoreBE.decrement_count,
    ``Discv5.StoreBE.count_zero_iff,
    ``Discv5.StoreBE.shifted_byte,
    ``Discv5.StoreBE.ARM64.image_decode,
    ``Discv5.StoreBE.ARM64.fetch_instruction,
    ``Discv5.StoreBE.ARM64.executeCall_effect,
    ``Discv5.StoreBE.ARM64.fetchedCall_effect,
    ``Discv5.StoreBE.ARM64.fetchedCall_keeps,
    ``Discv5.StoreBE.ARM64.kept_gpr,
    ``Discv5.StoreBE.X86_64.image_decode,
    ``Discv5.StoreBE.X86_64.initial_effect,
    ``Discv5.StoreBE.X86_64.branch_effect,
    ``Discv5.StoreBE.X86_64.decrement_effect,
    ``Discv5.StoreBE.X86_64.shift_effect,
    ``Discv5.StoreBE.X86_64.store_effect,
    ``Discv5.StoreBE.X86_64.copy_effect,
    ``Discv5.StoreBE.X86_64.increment_effect,
    ``Discv5.StoreBE.X86_64.return_effect,
    ``Discv5.StoreBE.X86_64.fetch_instruction,
    ``Discv5.StoreBE.X86_64.fetchedCall_effect,
    ``Discv5.StoreBE.X86_64.executeCall_keeps,
    ``Discv5.StoreBE.X86_64.Retires.unique]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
