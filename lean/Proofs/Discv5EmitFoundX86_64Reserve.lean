import Proofs.Discv5EmitFoundX86_64Action
import Proofs.Discv5EmitFoundX86_64Restore
import Requirements.Discv5EmitFoundX86_64

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spills writeN_outside read_word_unchanged spill_one_less)
open Discv5.Action.X86_64 (group_span region_subset)

attribute [local irreducible] byteList

set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

def Fits (s : Cpu) : Prop :=
  (length (cachedLength s)) ≤ Discv5.Action.X86_64.capacity s - Action.bufferHeader - Discv5.Action.X86_64.used s

instance (s : Cpu) : Decidable (Fits s) := inferInstanceAs (Decidable (_ ≤ _))

def Boundary (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬(actionStack s).Contains a → ¬(Discv5.Action.X86_64.loan s).Contains a →
    m.read a = (actionEntryState s).mem.read a

theorem Boundary.bodyFrame {g : Grants} {actual : Nat} {s : Cpu} {m : Mem} (entry : Entry g actual s)
    (known : Boundary s m) : ∀ a, ¬(stack s).Contains a → ¬(actionStack s).Contains a →
      ¬(Discv5.Action.X86_64.loan s).Contains a → m.read a = s.mem.read a :=
  fun a caller nested buffer => (known a nested buffer).trans (action_frame entry a caller)

theorem loan_valid {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    (Discv5.Action.X86_64.loan s).Valid := by
  unfold Discv5.Action.X86_64.loan
  rw [entry.capacityHeader]
  exact entry.bufferValid

theorem action_valid {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    (actionBytes s).Valid := by
  have valid := loan_valid entry
  change (Discv5.Action.X86_64.buffer s).toNat + Discv5.Action.X86_64.capacity s ≤ 2^64 at valid
  have header := entry.usedFits
  rw [← entry.capacityHeader] at header
  unfold Fits at fits
  have extent : Action.bufferHeader + Discv5.Action.X86_64.used s + (length (cachedLength s)) ≤ Discv5.Action.X86_64.capacity s := by omega
  change (Discv5.Action.X86_64.buffer s + BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.X86_64.used s)).toNat + (length (cachedLength s)) ≤ 2^64
  have positive : 0 < (length (cachedLength s)) := by have h := (record_length_bounds (cachedLength s)).1; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show Action.bufferHeader + Discv5.Action.X86_64.used s < 2^64 by omega),
    Nat.mod_eq_of_lt (show (Discv5.Action.X86_64.buffer s).toNat + (Action.bufferHeader + Discv5.Action.X86_64.used s) < 2^64 by omega)]
  omega

theorem action_in_loan {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    ∀ a, (actionBytes s).Contains a → (Discv5.Action.X86_64.loan s).Contains a := by
  have header := entry.usedFits
  rw [← entry.capacityHeader] at header
  unfold Fits at fits
  exact region_subset (group_span (loan_valid entry) (off := Action.bufferHeader + Discv5.Action.X86_64.used s) (n := (length (cachedLength s)))
    (by change Action.bufferHeader + Discv5.Action.X86_64.used s + (length (cachedLength s)) ≤ Discv5.Action.X86_64.capacity s; omega))

theorem nonzero_output {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (fits : Fits s) :
    (actionBytes s).base ≠ 0#64 := by
  intro q
  have header := entry.usedFits
  rw [← entry.capacityHeader] at header
  have bound := loan_valid entry
  change (Discv5.Action.X86_64.buffer s).toNat + Discv5.Action.X86_64.capacity s ≤ 2^64 at bound
  unfold Fits at fits
  have pos : 0 < (length (cachedLength s)) := by have h := (record_length_bounds (cachedLength s)).1; omega
  have low : 0 < Action.bufferHeader + Discv5.Action.X86_64.used s := by unfold Action.bufferHeader; omega
  have hz := congrArg BitVec.toNat q
  change (Discv5.Action.X86_64.buffer s + BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.X86_64.used s)).toNat = 0 at hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show Action.bufferHeader + Discv5.Action.X86_64.used s < 2^64 by omega),
    Nat.mod_eq_of_lt (show (Discv5.Action.X86_64.buffer s).toNat + (Action.bufferHeader + Discv5.Action.X86_64.used s) < 2^64 by omega)] at hz
  omega

theorem count_in_loan {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) :
    ∀ a, (usedWord s).Contains a → (Discv5.Action.X86_64.loan s).Contains a := by
  have header := entry.usedFits
  rw [← entry.capacityHeader] at header
  unfold Action.bufferHeader at header
  exact region_subset (group_span (loan_valid entry) (off := 16) (n := 8) (by
    change 24 ≤ Discv5.Action.X86_64.capacity s
    omega))

abbrev CheckedAction := Equal Discv5.Action.X86_64.requirements

theorem checked_result {g : Grants} {actual : Nat} {s v : Cpu}
    (entry : Entry g actual s) (result : Discv5.Action.X86_64.Result (actionEntryState s) v) :
    Boundary s v.mem ∧
    (if Fits s then
      v.regs.rax = (actionBytes s).base ∧
      v.mem.readSize .q (usedWord s).base = BitVec.ofNat 64 (Discv5.Action.X86_64.used s + (length (cachedLength s))) ∧
      (∀ i < (length (cachedLength s)), v.mem.read ((actionBytes s).base + BitVec.ofNat 64 i) =
        (⟨Action.bufferHeader + Discv5.Action.X86_64.used s, (length (cachedLength s)), Discv5.Action.X86_64.used s + (length (cachedLength s)), kind⟩ :
          Action.Reservation).byte i) ∧
      ∀ a, ¬(actionStack s).Contains a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        v.mem.read a = (actionEntryState s).mem.read a
    else v.regs.rax = 0 ∧ ∀ a, ¬(actionStack s).Contains a → v.mem.read a = (actionEntryState s).mem.read a) := by
  let u := actionEntryState s
  obtain ⟨_, buffer, cap, used⟩ := decoded_entry entry
  have frame : Discv5.Action.X86_64.stack u = actionStack s := by
    change Region.mk (s.regs.rsp - 64#64 - 64#64) 64 = Region.mk (s.regs.rsp - 128#64) 64
    rw [BitVec.sub_sub]
    rfl
  have output : Discv5.Action.X86_64.output u = (actionBytes s).base := by
    change Discv5.Action.X86_64.output u = Discv5.Action.X86_64.output s
    unfold Discv5.Action.X86_64.output
    rw [buffer, used]
  have exactSize : Discv5.Action.X86_64.size u = (length (cachedLength s)) := request_size entry
  have exactKind : Discv5.Action.X86_64.kind u = kind := rfl
  have count : Discv5.Action.X86_64.countField u = (usedWord s).base := by
    change Discv5.Action.X86_64.buffer u + 16#64 = Discv5.Action.X86_64.buffer s + 16#64
    rw [buffer]
  change Discv5.Action.X86_64.Result u v at result
  unfold Discv5.Action.X86_64.Result at result
  rw [cap, used, exactSize, exactKind] at result
  by_cases fits : Fits s
  · rw [Action.reference_fits fits] at result
    have stable : ∀ a, ¬(actionStack s).Contains a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
        v.mem.read a = u.mem.read a := by
      intro a offStack offAction offCount
      exact result.2.2.2 a (frame.symm ▸ offStack) (by
        unfold Discv5.Action.X86_64.ResultBytes
        rw [count, output, exactSize]
        exact fun touched => touched.elim offCount offAction)
    refine ⟨fun a offStack offLoan => stable a offStack
      (fun x => offLoan (action_in_loan entry fits a x)) (fun x => offLoan (count_in_loan entry a x)), ?_⟩
    rw [if_pos fits]
    refine ⟨result.1.trans output, ?_, ?_, stable⟩
    · rw [← count]
      exact result.2.1
    · rw [← output]
      exact result.2.2.1
  · rw [Action.reference_short (Nat.lt_of_not_ge fits)] at result
    have stable : ∀ a, ¬(actionStack s).Contains a → v.mem.read a = u.mem.read a :=
      fun a no => result.2 a (frame.symm ▸ no)
    refine ⟨fun a off _ => stable a off, ?_⟩
    rw [if_neg fits]
    exact ⟨result.1, stable⟩

end Discv5.EmitFound.X86_64
