import Proofs.Discv5EmitRecordARM64Action
import Proofs.Discv5EmitRecordARM64Restore
import Requirements.Discv5EmitRecordARM64

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC write_permission slice_write)
open Discv5.Bucket.ARM64 (offset_in read32_agrees slot write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

structure Boundary (initial : State) (m : Memory) : Prop where
  perms : ∀ a, m.perm a = initial.mem.perm a
  cells : ∀ a, ¬ (actionStack initial).Contains a → ¬ (Discv5.Action.ARM64.loan initial).Contains a →
    m.cells a = (spilled initial).cells a

theorem Boundary.write {s : State} {m : Memory} (known : Boundary s m) (address : Address)
    (bytes : List (BitVec 8))
    (within : ∀ i < bytes.length, (Discv5.Action.ARM64.loan s).Contains (address + BitVec.ofNat 64 i)) :
    Boundary s (m.writeBytes address bytes) := by
  refine ⟨fun a => (writeBytes_perm _ _ _ _).trans (known.perms a), ?_⟩
  intro a noStack noLoan
  rw [show (m.writeBytes address bytes).cells a = m.cells a from writeBytes_outside m address a bytes (by
    rintro ⟨i, fit, rfl⟩
    exact noLoan (within i fit))]
  exact known.cells a noStack noLoan

theorem input_in_readState {actual : Nat} {s : State} (entry : Entry actual s)
    {a : Address} (inside : (input s).Contains a) : (readState s).Contains a := by
  have bound := entry.stateValid
  change (stateAddress s + 192#64).toNat ≤ a.toNat ∧ a.toNat < (stateAddress s + 192#64).toNat + cachedLength s at inside
  rw [BitVec.toNat_add, show (192#64).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)] at inside
  change (stateAddress s + 184#64).toNat ≤ a.toNat ∧ a.toNat < (stateAddress s + 184#64).toNat + (cachedLength s + 8)
  rw [BitVec.toNat_add, show (184#64).toNat = 184 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Boundary.inputCells {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) {a : Address} (inside : (input s).Contains a) : m.cells a = s.mem.cells a := by
  have stateBound := input_in_readState entry inside
  rw [known.cells a ((entry.stacksApart (readState s) (by simp [readRegions])).2 a stateBound)
    (entry.bufferApart (readState s) (by simp [readRegions]) a stateBound)]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    ((entry.stacksApart (readState s) (by simp [readRegions])).1 a stateBound)

theorem Boundary.image {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) (r : Region) (code : r ∈ imageRegions s) (offset : Nat)
    (fits : offset + 4 ≤ r.size) :
    (r.base + BitVec.ofNat 64 offset).toNat % 4 = 0 →
    s.mem.canExec (r.base + BitVec.ofNat 64 offset) 4 = true →
    (r.base + BitVec.ofNat 64 offset).toNat % 4 = 0 ∧
    m.canExec (r.base + BitVec.ofNat 64 offset) 4 = true ∧
    m.read32 (r.base + BitVec.ofNat 64 offset) = s.mem.read32 (r.base + BitVec.ofNat 64 offset) := by
  intro aligned grant
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [write_permission _ _ _ _ known.perms]
  · apply read32_agrees
    intro i hi
    have there : r.Contains (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in (entry.codeValid r code) (by omega)
    have read : r ∈ readRegions s := by simp [readRegions, code]
    rw [known.cells _ ((entry.stacksApart r (by simp [readRegions, code])).2 _ there)
      (entry.bufferApart r read _ there)]
    exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
      ((entry.stacksApart r (by simp [readRegions, code])).1 _ there)

theorem Boundary.callerImage {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) : ImageLoaded s.pc m := by
  intro i
  obtain ⟨align, grant, enc⟩ := entry.callerImage i
  obtain ⟨aligned, exec, word⟩ := known.image entry (callerCode s) (by simp [imageRegions]) (4 * i.val)
    (by change 4 * i.val + 4 ≤ 108; have := i.isLt; omega) align grant
  exact ⟨aligned, exec, word.trans enc⟩

theorem Boundary.copyImage {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) m := by
  intro i
  obtain ⟨align, grant, enc⟩ := entry.copyImage i
  obtain ⟨aligned, exec, word⟩ := known.image entry (copyCode s) (by simp [imageRegions]) (4 * i.val)
    (by change 4 * i.val + 4 ≤ 48; have := i.isLt; omega) align grant
  exact ⟨aligned, exec, word.trans enc⟩

theorem Boundary.savedByte {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) {k i : Nat} (fit : k < 12) (hi : i < 8) :
    m.cells (slot (stack s).base k + BitVec.ofNat 64 i) =
      (spilled s).cells (slot (stack s).base k + BitVec.ofNat 64 i) := by
  have a := offset_in (stack_valid entry) (show 8 * k + i < (stack s).size by change 8 * k + i < 96; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at a
  have own : (stack s).Contains (slot (stack s).base k + BitVec.ofNat 64 i) := a
  apply known.cells
  · intro other
    have top := stack_pointer_nat entry
    have low := entry.stackLower
    have sub : (actionStack s).base.toNat = s.sp.toNat - 192 := BitVec.toNat_sub_of_le low
    change (s.sp - 192#64).toNat ≤ _ ∧ _ < (s.sp - 192#64).toNat + 96 at other
    change (s.sp - 96#64).toNat ≤ _ ∧ _ < (s.sp - 96#64).toNat + 96 at own
    change (s.sp - 192#64).toNat = _ at sub
    change (s.sp - 96#64).toNat = _ at top
    omega
  · intro loan
    exact (entry.stacksApart (Discv5.Action.ARM64.loan s) (by simp)).1 _ loan own

theorem Boundary.saved {s : State} {m : Memory} {actual : Nat} (entry : Entry actual s)
    (known : Boundary s m) : SavedFrame s m := by
  refine ⟨known.callerImage entry, ?_, ?_⟩
  · intro k fit
    exact read_word (fun i hi => known.savedByte entry fit hi)
  · intro k fit
    rw [Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun i hi => known.savedByte entry fit hi)]
    exact saved_readable entry 6 fit

def Fits (s : State) : Prop :=
  length (cachedLength s) ≤ Discv5.Action.ARM64.capacity s - Action.bufferHeader - Discv5.Action.ARM64.used s

instance (s : State) : Decidable (Fits s) := inferInstanceAs (Decidable (_ ≤ _))

theorem available_extent {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s) :
    Action.bufferHeader + Discv5.Action.ARM64.used s + length (cachedLength s) ≤ actual := by
  unfold Fits at fits
  have header := entry.usedFits
  rw [entry.sizeHeader] at fits
  omega

theorem action_base_nat {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s) :
    (actionBytes s).base.toNat = (Discv5.Action.ARM64.buffer s).toNat + Action.bufferHeader + Discv5.Action.ARM64.used s := by
  have ext := available_extent entry fits
  have valid := entry.bufferValid
  change (Discv5.Action.ARM64.buffer s).toNat + actual ≤ 2^64 at valid
  have count : Action.bufferHeader + Discv5.Action.ARM64.used s < 2^64 := by have pos := (record_length_bounds (cachedLength s)).1; omega
  change (Discv5.Action.ARM64.buffer s + BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.ARM64.used s)).toNat = _
  have sum : (Discv5.Action.ARM64.buffer s).toNat +
      (BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.ARM64.used s)).toNat < 2^64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt count]
    have pos := (record_length_bounds (cachedLength s)).1
    omega
  rw [BitVec.toNat_add_of_lt sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count]
  omega

theorem action_extent_valid {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s) :
    (actionBytes s).Valid := by
  have ext := available_extent entry fits
  have valid := entry.bufferValid
  change (Discv5.Action.ARM64.buffer s).toNat + actual ≤ 2^64 at valid
  change (actionBytes s).base.toNat + length (cachedLength s) ≤ 2^64
  rw [action_base_nat entry fits]
  omega

theorem action_inside_loan {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s) :
    ∀ a, (actionBytes s).Contains a → (Discv5.Action.ARM64.loan s).Contains a := by
  intro a h
  have ext := available_extent entry fits
  change (actionBytes s).base.toNat ≤ a.toNat ∧ a.toNat < (actionBytes s).base.toNat + length (cachedLength s) at h
  change (Discv5.Action.ARM64.buffer s).toNat ≤ a.toNat ∧
      a.toNat < (Discv5.Action.ARM64.buffer s).toNat + Discv5.Action.ARM64.capacity s
  rw [action_base_nat entry fits] at h
  rw [entry.sizeHeader]
  omega

theorem output_positive {actual : Nat} {s : State} (entry : Entry actual s) (fits : Fits s) :
    (actionBytes s).base ≠ 0#64 := by
  intro h
  have low := action_base_nat entry fits
  rw [h] at low
  unfold Action.bufferHeader at low
  change 0 = _ at low
  omega

theorem payload_writable {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (boundary : Boundary s m) (fits : Fits s) (off width : Nat) (placed : off + width ≤ length (cachedLength s)) :
    m.canWrite ((actionBytes s).base + BitVec.ofNat 64 off) width = true := by
  have ext := available_extent entry fits
  unfold Memory.canWrite
  rw [write_permission _ _ _ _ boundary.perms]
  change s.mem.canWrite _ _ = true
  change s.mem.canWrite (Discv5.Action.ARM64.buffer s +
    BitVec.ofNat 64 (Action.bufferHeader + Discv5.Action.ARM64.used s) + BitVec.ofNat 64 off) width = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slice_write s.mem (Discv5.Action.ARM64.buffer s) actual _ width entry.bufferWrite (by omega)

end Discv5.EmitRecord.ARM64
