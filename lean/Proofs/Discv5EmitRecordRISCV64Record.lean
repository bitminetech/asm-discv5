import Proofs.Discv5EmitRecordRISCV64RecordMemory
import Proofs.Discv5CopyRISCV64Contract
import Proofs.Discv5EmitRecordRISCV64Return

namespace Discv5.EmitRecord.RISCV64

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
  have enough := (allocation_bounds entry).1
  have payload : ¬(payloadRegion p s).Contains a := by
    intro its
    have later := (payload_inside entry fits its).1
    omega
  have found (j : Nat) (hj : j < 8) : a ≠ publishedLengthAddress p s + BitVec.ofNat 64 j := by
    intro equal
    rw [length_offset_addr] at equal
    rw [equal, output_index_nat entry fits (by omega)] at below
    omega
  exact (copied_stable_byte entry fits copied buf payload).trans (before_length_byte entry fits buf found)

theorem copied_header {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base)
    (i : Nat) (hi : i < lengthOffset) :
    (view p u).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) := by
  let a := (outputRegion p s).base + BitVec.ofNat 64 i
  have small : i < 16 := hi
  have enough := (allocation_bounds entry).1
  have nat : a.toNat = (outputRegion p s).base.toNat + i := output_index_nat entry fits (by omega)
  have owned : (outputRegion p s).Contains a := output_inside entry fits (by omega)
  have buf := action_in_buffer entry fits (.inl owned)
  have payload : ¬(payloadRegion p s).Contains a := by
    intro its
    have later := (payload_inside entry fits its).1
    omega
  have found (j : Nat) (hj : j < 8) : a ≠ publishedLengthAddress p s + BitVec.ofNat 64 j := by
    intro equal
    have same := congrArg BitVec.toNat (equal.trans (length_offset_addr p s j))
    rw [nat, output_index_nat entry fits (by omega)] at same
    omega
  exact (copied_stable_byte entry fits copied buf payload).trans (before_length_byte entry fits buf found)

theorem copied_length {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (copied : CopyReturned p s (copyStart p s t base) u base) :
    mappedBytes (view p u) (publishedLengthAddress p s) 8 = lengthWord p s := by
  have byte (j : Nat) (hi : j < 8) :
      (view p u).byteAt (publishedLengthAddress p s + BitVec.ofNat 64 j) = ((lengthWord p s >>> (8 * j)).setWidth 8) := by
    have buf := (length_grant entry fits).1 j hi
    have enough := (allocation_bounds entry).1
    have payload : ¬(payloadRegion p s).Contains (publishedLengthAddress p s + BitVec.ofNat 64 j) := by
      intro inside
      have earlier := (payload_inside entry fits inside).1
      rw [length_offset_addr, output_index_nat entry fits (by omega)] at earlier
      omega
    exact (copied_stable_byte entry fits copied buf payload).trans (write_length_byte entry fits j hi)
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  have octet : bit / 8 < 8 := by omega
  have sub : bit % 8 < 8 := by omega
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  have get := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p u) (publishedLengthAddress p s) (bit / 8) octet)
  dsimp only at get
  rw [BitVec.getLsbD_extractLsb'] at get
  simp only [sub, decide_true, Bool.true_and, split] at get
  rw [get, byte _ octet]
  simp [BitVec.getLsbD_ushiftRight, sub, split]

def Published (p : Placement) (s : Machine) (r : Action.Reservation) (bytes : List (BitVec 8)) (t : Machine) : Prop :=
  mappedBytes (view p t) (countRegion p s).base 8 = BitVec.ofNat 64 r.usedAfter ∧
  (∀ i < lengthOffset, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = r.byte i) ∧
  mappedBytes (view p t) (publishedLengthAddress p s) 8 = lengthWord p s ∧
  (∀ i < cachedLength p s, bytes[i]? = some ((view p t).byteAt ((payloadRegion p s).base + BitVec.ofNat 64 i))) ∧
  (∀ i, 24 + cachedLength p s ≤ i → i < allocationSize p s →
    (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = 0)

def ResultFor (p : Placement) (s t : Machine) (r : Option (Action.Reservation × List (BitVec 8))) : Prop :=
  match r with
  | none => ∀ a, ¬privatePhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  | some (slot, bytes) => Published p s slot bytes t ∧
      ∀ a, ¬privatePhysical p s a → ¬outputPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def Result (p : Placement) (s t : Machine) : Prop :=
  ResultFor p s t (if Fits p s then some (reservation p s, cachedBytes p s) else none) ∧
  ∀ record, Encodes p s record → ResultFor p s t
    ((reference (Discv5.Action.RISCV64.capacity p s) (Discv5.Action.RISCV64.used p s) record).map
      (fun row => (row.reservation, row.encoding.data.toList.map UInt8.toBitVec)))

theorem ethlib_result {p : Placement} {s t : Machine}
    (raw : ResultFor p s t (if Fits p s then some (reservation p s, cachedBytes p s) else none)) :
    Result p s t := by
  refine ⟨raw, ?_⟩
  intro record encoded
  obtain ⟨bytes, encoding, cache⟩ := encoded
  rw [reference_encoded _ _ encoding]
  have byteCount : cachedLength p s = bytes.size := by
    have equality := congrArg List.length cache
    simpa [cachedBytes, Discv5.Copy.RISCV64.inputBytes_length] using equality
  have alignedSize : length bytes.size = allocationSize p s := by rw [← byteCount]; rfl
  rw [alignedSize]
  by_cases fits : Fits p s
  · rw [Action.reference_fits fits]
    rw [if_pos fits, cache] at raw
    exact raw
  · rw [Action.reference_short (Nat.lt_of_not_ge fits)]
    rw [if_neg fits] at raw
    exact raw

theorem emitted_record {p : Placement} {s t u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (acted : ActionReturned p s t base)
    (copied : CopyReturned p s (copyStart p s t base) u base) : Published p s (reservation p s) (cachedBytes p s) u := by
  have result := action_invocation_result entry acted
  rw [if_pos fits] at result
  refine ⟨(copied_count entry fits copied).trans result.2.1, ?_, copied_length entry fits copied, ?_, ?_⟩
  · intro i hi
    have enough := (allocation_bounds entry).1
    have tag : i < 16 := hi
    exact (copied_header entry fits copied i hi).trans (result.2.2.1 i (by omega))
  · intro i hi
    unfold cachedBytes
    rw [byte_at_index p s (input p s).base (cachedLength p s) i hi, copied_encoding_byte entry fits acted copied i hi]
  · intro i padding room
    let a := (outputRegion p s).base + BitVec.ofNat 64 i
    have nat : a.toNat = (outputRegion p s).base.toNat + i := output_index_nat entry fits room
    have owned := action_in_buffer entry fits (.inl (output_inside entry fits room))
    have noPayload : ¬(payloadRegion p s).Contains a := by
      intro hit
      have inside := (payload_inside entry fits hit).2
      omega
    have noLength (j : Nat) (hj : j < 8) : a ≠ publishedLengthAddress p s + BitVec.ofNat 64 j := by
      intro equal
      have same := congrArg BitVec.toNat (equal.trans (length_offset_addr p s j))
      have enough := (allocation_bounds entry).1
      rw [nat, output_index_nat entry fits (by omega)] at same
      omega
    have stable := (copied_stable_byte entry fits copied owned noPayload).trans (before_length_byte entry fits owned noLength)
    rw [stable]
    have zero : (reservation p s).byte i = 0 := by
      unfold Action.Reservation.byte Action.actionHeader
      have first : ¬i < 8 := by omega
      have second : ¬i < 16 := by omega
      simp only [if_neg first, if_neg second]
    exact (result.2.2.1 i room).trans zero

theorem dropped_result {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (acted : ActionReturned p s t base) (short : ¬Fits p s) :
    Result p s (returned s (afterBranch base t 27) base) := by
  have outcome := action_invocation_result entry acted
  rw [if_neg short] at outcome
  apply ethlib_result
  rw [if_neg short]
  unfold ResultFor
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
  apply ethlib_result
  rw [if_pos fits]
  have views : view p (returned s u base) = view p u := by
    unfold view
    rw [returned_mem]
  have exactRecord := emitted_record entry fits acted copied
  change Published p s (reservation p s) (cachedBytes p s) (returned s u base) ∧ _
  refine ⟨?_, ?_⟩
  · unfold Published at exactRecord ⊢
    rwa [views]
  · intro phys stackOut outputOut
    rw [returned_mem]
    have payloadOut : ¬(∃ a, (payloadRegion p s).Contains a ∧ p.physical a = phys) :=
      fun ⟨a, owned, eq⟩ => outputOut ⟨a, .inl (payload_subset entry fits owned), eq⟩
    have offStore (i : Nat) (hi : i < 8) : phys ≠ p.physical (publishedLengthAddress p s + BitVec.ofNat 64 i) := by
      intro eq
      have owns : (outputRegion p s).Contains (publishedLengthAddress p s + BitVec.ofNat 64 i) := by
        rw [length_offset_addr]
        have enough := (allocation_bounds entry).1
        exact output_inside entry fits (by omega)
      exact outputOut ⟨_, .inl owns, eq.symm⟩
    have offNested : ¬(∃ a, (nestedStack s).Contains a ∧ p.physical a = phys) :=
      fun ⟨a, owned, eq⟩ => stackOut ⟨a, .inr owned, eq⟩
    have offStack (a : Address) (owned : (stack s).Contains a) : p.physical a ≠ phys :=
      fun eq => stackOut ⟨a, .inl owned, eq⟩
    exact (copied.outsidePayload phys payloadOut).trans ((length_outside entry fits offStore).trans
      ((outcome.2.2.2 phys offNested outputOut).trans (action_memory entry offStack)))

end Discv5.EmitRecord.RISCV64
