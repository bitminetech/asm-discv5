import ImportedProofs.Secp256k1PublicKey.ARM64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.ARM64.ReturnABI

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Secp256k1PointMul.ARM64 (view view_pc view_sp view_reg view_live restore_linked_path)
open Secp256k1PointAffine.ARM64 (WrapperEntry WrapperReturned FunctionalStages images trace whole_replay
  exit exitEntry outputAffine inputAffine)

structure AffineReplay (s : State) (h : WrapperEntry (affineEntryView s)) (stages : FunctionalStages h)
    (t : State) : Prop where
  run : LinkedExecution (images s.pc) s (trace h.prefix stages.first.out) t
  returned : WrapperReturned s t
  output : outputAffine s t = inputAffine s
  frame : ∀ p, ¬ (affineScope s).exclusive p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem affine_replay {s : State} (h : WrapperEntry (affineEntryView s))
    (stages : FunctionalStages h) : ∃ t, AffineReplay s h stages t := by
  have restricted := whole_replay stages.first stages.grants
  have abi := h.returnABI stages.first stages.grants stages.exitGrants
  obtain ⟨out, path, seen, frame⟩ := restore_linked_path restricted s (rfl : affineEntryView s = _)
  refine ⟨out, path, ?_, ?_, frame⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [seen, view_live] using abi.live
    · simpa only [seen, view_sp, affineEntryView] using abi.stack
    · simpa only [seen, view_pc, view_reg, affineEntryView] using abi.pc
    · intro i
      simpa only [seen, view_reg, affineEntryView] using abi.preserved i
  · simpa only [seen, affine_output_view, affine_input_view] using stages.output

end Discv5.Imported.Secp256k1PublicKey.ARM64
