import ImportedProofs.Secp256k1PublicKey.RISCV64.RawPublication

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

structure BodyResources (base : Addr) (s : CPU) : Prop where
  entry : EntryGrants base s
  generatorPool : GeneratorPool base s
  multiply : MultiplyPool base s
  affine : AffinePool base s
  output : OutputPool s
  textValid : (⟨base, byteLength instructions + 2⟩ : Region).Valid
  textAway : (fullStack s).Disjoint ⟨base, byteLength instructions + 2⟩
  returnAddress : (s.reg 1).toNat % 2 = 0

def privateValue (s : CPU) := (digestWords s.mem (s.reg 10)).value

structure SuccessSerial (base : Addr) (s : CPU) where
  mul : MultiplyResources base s
  children : LinkedChildren base (mulEntry s) mul.raw (privateValue s)
  publication : PublishedResources base s children.affineOut
  replay : SuccessReplay base s children.mulOut children.affineOut children.mulEvents
    (children.affineStates.trace children.affineEntry.scoped) (privateValue s)

theorem text_after_stack {base : Addr} {s t : CPU} (h : BodyResources base s)
    (progress : MemoryProgress s t) : TextAdmission base t := by
  refine ⟨?_, ?_, h.entry.text.aligned, progress.exec h.entry.text.executable⟩
  · intro i fit
    have member := Crypto.ARM64.Imported.caller_region_contains_offset _ h.textValid i
      (by change _ < byteLength instructions + 2; omega)
    have kept := progress.frame _ (fun hx => h.textAway _ ⟨hx,member⟩)
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ kept)).trans (h.entry.text.loaded i fit)
  · intro i fit
    rw [progress.perms]
    exact h.entry.text.readOnly i fit

theorem success_serial {base : Addr} {s : CPU} (h : BodyResources base s) (key : validScalar (privateValue s)) :
    Nonempty (SuccessSerial base s) := by
  have mul := admit_multiply h.entry h.generatorPool h.multiply key
  obtain ⟨children⟩ := linked_children mul.raw mul.continuation mul.output mul.scalar key mul.generatorValue
    (fun _ _ replay info => admit_affine h.entry mul h.affine replay info)
  have mPC := mul_return_pc mul children.mulResult
  have mSP := mul_return_stack mul children.mulResult
  have mAfter := multiply_progress h.entry.stack mul children.mulRun children.mulResult
  have aPrefix := affine_call_certified (text_after_stack h mAfter) mPC
  have aEntry := affine_entry_effect mPC
  have source := h.generatorPool.preparation h.entry.stack h.entry.rejection.entry.dispatch.stack
    (valid_dispatch_pc h.entry key) (dispatch_progress h.entry)
  have publication := admit_publication h.entry h.output mul children.mulRun children.mulResult
    children.affineRun children.affineResult (mul_entry_output source.values.machine) h.textValid h.textAway
  have coords : Matches (privateValue s) (.valid (encodeCoordinates
      (readLimbs children.affineOut.mem (children.affineOut.reg 2 + 224#64)).value
      (readLimbs children.affineOut.mem (children.affineOut.reg 2 + 256#64)).value)) := by
    have eq : (enterAffine children.mulOut).reg 10 = children.affineOut.reg 2 + 224#64 := by
      rw [children.affineResult.sp, aEntry.2.2.1, aEntry.2.2.2.1]
    have x : Secp256k1PointAffine.RISCV64.xAddress (enterAffine children.mulOut) =
      (enterAffine children.mulOut).reg 10 := BitVec.add_zero _
    have y : Secp256k1PointAffine.RISCV64.yAddress (enterAffine children.mulOut) =
      (enterAffine children.mulOut).reg 10 + 32#64 := rfl
    have output := children.output
    rw [x,y,eq,BitVec.add_assoc,show 224#64 + 32#64 = 256#64 by decide] at output
    exact output
  have returned := successful_exit_effect publication.stack publication.output h.returnAddress
    publication.extent publication.separate coords publication.saved
  refine ⟨⟨mul,children,publication,⟨mul.certified,?_,?_,aPrefix,?_,?_,publication.certified,returned⟩⟩⟩
  · rw [throughMultiply_state]
    exact mul.raw.loaded
  · rw [throughMultiply_state]
    exact children.mulRun
  · rw [throughAffine_state]
    change Crypto.RISCV64.Linked.Loaded (Secp256k1PointAffine.RISCV64.familyAt (affineBase base)) (enterAffine children.mulOut).mem
    rw [← children.affinePC]
    exact children.affineEntry.image
  · rw [throughAffine_state]
    exact children.affineRun

end Discv5.Imported.Secp256k1PublicKey.RISCV64
