import ImportedProofs.Discv5HashARM64.Saved
import ImportedProofs.Discv5HashARM64.LocalTrace

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxHeartbeats 3000000 in
theorem return_after_call {base target : Address} {calls : CallWords}
    {s copied after : State} {observations : List Discv5.Copy.ARM64.Observation} {frame : Region}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied observations)
    (stackRead : ∀ p, (stackOwned s).Contains p → s.mem.canRead p 1 = true)
    (digestSeparate : (digestRegion s).Disjoint (stackOwned s))
    (wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned s))
    (wrapperDigest : (digestRegion s).Disjoint ⟨base, 132⟩)
    (frameOwned : ∀ p, frame.Contains p → (stackOwned s).Contains p)
    (frameSave : ∀ p, (savedRegion s).Contains p → ¬frame.Contains p)
    (effects : ∀ p, ¬frame.Contains p → ¬(digestRegion s).Contains p → after.mem.cells p = copied.mem.cells p)
    (sp : after.sp = stackInputAddress s) (resumed : after.pc = base + 100#64)
    (running : after.status = .Running) :
    ObservedSteps (program base calls) after (returnTrace (base + 100#64) (stackInputAddress s)
      (s.readReg64 .lr)) (reload after) ∧
      (reload after).pc = s.readReg64 .lr ∧ (reload after).sp = s.sp ∧
      ∀ i < 12, after.mem.read64 (after.sp + BitVec.ofNat 64 (336 + 8*i)) =
        s.readReg64 (savedRegister i) := by
  have savedOwned := (stack_spot entry.stack 96 96 (by decide) (by decide)).2
  have ⟨savedRead, savedWords⟩ := saved_after_child entry done stackRead
    (fun p h => effects p (frameSave p h) (fun o => digestSeparate p ⟨o, savedOwned p h⟩)) sp
  have loading : (program base calls).CodeLoaded after.mem := by
    apply native_image_preserved entry.wrapperLoaded
    intro i fit
    rw [wrapper_bytes] at fit
    obtain ⟨_, bound, _⟩ := codeLoaded_iff.mp entry.wrapperLoaded
    have valid : (⟨base, 132⟩ : Region).Valid := by
      simpa only [wrapper_bytes, show (program base calls).base = base from rfl] using bound
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ valid i fit
    have noStack : ¬(stackOwned s).Contains p := fun h => wrapperSeparate p ⟨inside, h⟩
    exact (effects p (fun h => noStack (frameOwned p h)) (fun h => wrapperDigest p ⟨h, inside⟩)).trans
      (copy_exterior entry done p noStack)
  have aligned : ({after with sp := after.sp + 336#64} : State).spAligned = true := by
    change ((after.sp + 336#64) &&& 15#64 == 0#64) = true
    rw [sp, saved_address, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.sp - BitVec.ofNat 64 96).toNat &&& 15 = 0
    rw [show (15 : Nat) = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact stack_16 entry.stack 96 (by decide) (by decide)
  have returns : (reload after).pc = s.readReg64 .lr := by
    change after.mem.read64 (after.sp + 336#64 + 8#64) = s.readReg64 .lr
    rw [BitVec.add_assoc]
    exact savedWords 1 (by decide)
  have traced := observed_restore_steps base calls after loading resumed running aligned savedRead
  rw [resumed, sp, returns] at traced
  refine ⟨traced, returns, ?_, savedWords⟩
  · change after.sp + 336#64 + 96#64 = s.sp
    rw [sp, saved_address]
    simp [savedArea, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Discv5.Hash.ARM64
