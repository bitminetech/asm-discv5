import Proofs.Discv5EmitDoneRISCV64RecordMemory
import Proofs.Discv5EmitDoneRISCV64Return

namespace Discv5.EmitDone.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.NodeRemove.RISCV64 (mappedBytes_congr_at)

set_option Elab.async false
set_option maxRecDepth 5000

theorem copied_count {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base) :
    mappedBytes (view p u) (countRegion p s).base 8 = mappedBytes (view p t) (countRegion p s).base 8 := by
  apply mappedBytes_congr_at
  intro i hi
  let a := (countRegion p s).base + BitVec.ofNat 64 i
  have own : (countRegion p s).Contains a := count_inside entry hi
  have buf := action_in_buffer entry fits (.inr own)
  have below := count_before_output entry fits own
  have payload : ¬(payloadRegion p s).Contains a := by
    intro its
    have later := (payload_address_in_output entry fits its).1
    omega
  have found (j : Nat) (hj : j < 8) : a ≠ foundAddress p s + BitVec.ofNat 64 j := by
    intro equal
    rw [found_offset_addr] at equal
    rw [equal, output_index_nat entry fits (by omega)] at below
    omega
  exact (copied_stable_byte entry fits copied buf payload).trans (before_found_byte entry fits buf found)

theorem copied_header {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base)
    (i : Nat) (hi : i < targetOffset) :
    (view p u).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) := by
  let a := (outputRegion p s).base + BitVec.ofNat 64 i
  have small : i < 16 := hi
  have nat : a.toNat = (outputRegion p s).base.toNat + i := output_index_nat entry fits (by omega)
  have owned : (outputRegion p s).Contains a := output_inside entry fits (by omega)
  have buf := action_in_buffer entry fits (.inl owned)
  have payload : ¬(payloadRegion p s).Contains a := by
    intro its
    have later := (payload_address_in_output entry fits its).1
    omega
  have found (j : Nat) (hj : j < 8) : a ≠ foundAddress p s + BitVec.ofNat 64 j := by
    intro equal
    have same := congrArg BitVec.toNat (equal.trans (found_offset_addr p s j))
    rw [nat, output_index_nat entry fits (by omega)] at same
    omega
  exact (copied_stable_byte entry fits copied buf payload).trans (before_found_byte entry fits buf found)

theorem copied_found {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base) :
    mappedBytes (view p u) (foundAddress p s) 8 = foundValue s := by
  have byte (j : Nat) (hi : j < 8) :
      (view p u).byteAt (foundAddress p s + BitVec.ofNat 64 j) = ((foundValue s >>> (8 * j)).setWidth 8) := by
    have buf := (found_grant entry fits).1 j hi
    have payload : ¬(payloadRegion p s).Contains (foundAddress p s + BitVec.ofNat 64 j) := by
      intro inside
      have earlier := (payload_address_in_output entry fits inside).2
      rw [found_offset_addr, output_index_nat entry fits (by omega)] at earlier
      omega
    exact (copied_stable_byte entry fits copied buf payload).trans (write_found_byte entry fits j hi)
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  have octet : bit / 8 < 8 := by omega
  have sub : bit % 8 < 8 := by omega
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  have get := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p u) (foundAddress p s) (bit / 8) octet)
  dsimp only at get
  rw [BitVec.getLsbD_extractLsb'] at get
  simp only [sub, decide_true, Bool.true_and, split] at get
  rw [get, byte _ octet]
  simp [BitVec.getLsbD_ushiftRight, sub, split]

theorem emitted_record {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s t base)
    (copied : CopyReturned p s (copyStart p s t base) u base) : Published p s (publishedRecord p s) u := by
  have result := action_invocation_result entry acted
  rw [if_pos fits] at result
  refine ⟨(copied_count entry fits copied).trans result.2.1, ?_, ?_, copied_found entry fits copied⟩
  · intro i hi
    exact (copied_header entry fits copied i hi).trans (result.2.2.1 i (by unfold targetOffset length at *; omega))
  · intro i hi
    exact copied_target entry fits acted copied i hi

theorem dropped_result {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (acted : ActionReturned p s t base) (short : ¬Fits p s) :
    Result p s (returned s (afterBranch base t 26) base) := by
  have outcome := action_invocation_result entry acted
  rw [if_neg short] at outcome
  unfold Result expected reference
  rw [Action.reference_short (Nat.lt_of_not_ge short)]
  intro phys outside
  rw [returned_mem]
  change t.mem[phys.toNat]? = _
  have offNested : ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) :=
    fun ⟨a, owned, eq⟩ => outside ⟨a, .inr owned, eq⟩
  have offStack (a : Address) (owned : (stack s).Contains a) : p.physical a ≠ phys :=
    fun eq => outside ⟨a, .inl owned, eq⟩
  exact (outcome.2 phys offNested).trans (action_memory entry offStack)

theorem emitted_result {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s t base)
    (copied : CopyReturned p s (copyStart p s t base) u base) : Result p s (returned s u base) := by
  have outcome := action_invocation_result entry acted
  rw [if_pos fits] at outcome
  unfold Result expected reference
  rw [Action.reference_fits fits]
  have views : view p (returned s u base) = view p u := by
    unfold view
    rw [returned_mem]
  have exactRecord := emitted_record entry fits acted copied
  change Published p s (publishedRecord p s) (returned s u base) ∧ _
  refine ⟨?_, ?_⟩
  · unfold Published at exactRecord ⊢
    rwa [views]
  · intro phys stackOut outputOut
    rw [returned_mem]
    have payloadOut : ¬(∃ a, (payloadRegion p s).Contains a ∧ p.physical a = phys) :=
      fun ⟨a, owned, eq⟩ => outputOut ⟨a, .inl (payload_subset entry fits owned), eq⟩
    have offStore (i : Nat) (hi : i < 8) : phys ≠ p.physical (foundAddress p s + BitVec.ofNat 64 i) := by
      intro eq
      have owns : (outputRegion p s).Contains (foundAddress p s + BitVec.ofNat 64 i) := by
        rw [found_offset_addr]
        exact output_inside entry fits (by omega)
      exact outputOut ⟨_, .inl owns, eq.symm⟩
    have offNested : ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) :=
      fun ⟨a, owned, eq⟩ => stackOut ⟨a, .inr owned, eq⟩
    have offStack (a : Address) (owned : (stack s).Contains a) : p.physical a ≠ phys :=
      fun eq => stackOut ⟨a, .inl owned, eq⟩
    exact (copied.outsidePayload phys payloadOut).trans ((found_outside entry fits offStore).trans
      ((outcome.2.2.2 phys offNested outputOut).trans (action_memory entry offStack)))

end Discv5.EmitDone.RISCV64
