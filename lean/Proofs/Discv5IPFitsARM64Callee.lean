import Proofs.Discv5IPFitsARM64Candidate
import Proofs.Discv5IPFitsReference

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private theorem read8_word (m : Memory) (base : Address) (i : Nat) (fit : i < 8) :
    (m.read64 base).extractLsb' (i * 8) 8 = m.read8 (base + BitVec.ofNat 64 i) := by
  have outcomes : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases outcomes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Memory.read64, Nat.reduceMul, BitVec.extractLsb'_append_eq_ite]
    simp

theorem endpoint_byte (m : Memory) (p : Address) (i : Nat) (fit : i < 16) :
    (endpoint m p).byte i = m.read8 (p + 16#64 + BitVec.ofNat 64 i) := by
  by_cases lower : i < 8
  · simp only [Endpoint.byte, if_pos lower]
    exact read8_word m (p + 16#64) i lower
  · simp only [Endpoint.byte, if_neg lower]
    change (m.read64 (p + 24#64)).extractLsb' ((i - 8) * 8) 8 = _
    rw [read8_word _ _ _ (by omega)]
    congr 1
    have delta : 8 + (i - 8) = i := by omega
    have shift : p + 24#64 = p + 16#64 + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
    rw [shift, BitVec.add_assoc (p + 16#64), ← BitVec.ofNat_add, delta]

theorem prefix_byte_left {s : State} (entry : Entry s) {index i : Nat}
    (listed : index < slots) (fit : i < 16) :
    (spilled s).read8 (slotBase s index + 0x58#64 + BitVec.ofNat 64 i) = (slot s index).endpoint.byte i := by
  rw [slot, endpoint_byte _ _ _ fit]
  change (spilled s).read8 (slotBase s index + 0x58#64 + BitVec.ofNat 64 i) =
    s.mem.read8 (slotBase s index + 0x48#64 + 16#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc (slotBase s index) 0x48#64 16#64]
  have eq : 0x48#64 + 16#64 = 0x58#64 := rfl
  rw [eq]
  unfold Memory.read8
  rw [slot_footprint entry (off := 88) (width := 16) listed (by decide) i fit]

theorem prefix_byte_right {s : State} (entry : Entry s) {i : Nat} (fit : i < 16) :
    (spilled s).read8 (candidateBase s + 16#64 + BitVec.ofNat 64 i) = (candidate s).byte i := by
  rw [candidate, endpoint_byte _ _ _ fit]
  unfold Memory.read8
  have cell := loan_footprint entry (loan_valid entry).2.1
    (entry.separateFrame (candidateLoan s) (by simp)) (off := 8) (width := 16) (by change 8 + 16 ≤ 24; decide) i fit
  change (spilled s).cells (candidateBase s + 8#64 + 8#64 + BitVec.ofNat 64 i) =
    s.mem.cells (candidateBase s + 8#64 + 8#64 + BitVec.ofNat 64 i) at cell
  rw [BitVec.add_assoc (candidateBase s) 8#64 8#64] at cell
  exact congrArg (fun cell => match cell with | some (_, b) => b | none => 0#8) cell

theorem slot_prefix_loan {initial s : State} (entry : Entry initial) (cursor : Cursor initial 41 s)
    {index : Nat} (listed : index < slots)
    (left : s.readReg64 .x0 = slotBase initial index + 0x58)
    (right : s.readReg64 .x1 = candidateBase initial + 16)
    (bits : (s.readReg64 .x2).toNat = (policy initial).prefix (candidate initial)) :
    Discv5.Requirements.PrefixEqual.ARM64.Entry (enterCall initial s .subnetPrefix) := by
  let child := enterCall initial s .subnetPrefix
  have facts : child.pc = prefixTarget initial.pc ∧ child.mem = spilled initial ∧
      Discv5.Requirements.PrefixEqual.ARM64.left child = slotBase initial index + 0x58 ∧
      Discv5.Requirements.PrefixEqual.ARM64.right child = candidateBase initial + 16 := by
    exact ⟨rfl, cursor.mem, (write_other _ _ _ _ _ (by decide)).trans left, (write_other _ _ _ _ _ (by decide)).trans right⟩
  have childBits : Discv5.Requirements.PrefixEqual.ARM64.bits child = (policy initial).prefix (candidate initial) := by
    change (child.readReg64 .x2).toNat = _
    exact (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans bits
  have count : Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 16 := by
    unfold Discv5.Requirements.PrefixEqual.ARM64.count
    rw [childBits]
    exact prefixBytes_within _ entry.prefixFits
  have pValid := (loan_valid entry).2.2.2
  have candValid := (loan_valid entry).2.1
  have listed' := slot_offset_fits listed (off := 88) (width := 16) (by decide)
  have leftValid : (Region.mk (slotBase initial index + 0x58) (Discv5.Requirements.PrefixEqual.ARM64.count child)).Valid := by
    have valid := pValid
    change (tableBase initial).toNat + slots * stride ≤ 2^64 at valid
    have start := slot_address_add initial index 88
    change (slotBase initial index + 0x58#64).toNat + Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 2^64
    rw [start, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show index * stride + 88 < 2^64 by omega),
      Nat.mod_eq_of_lt (show (tableBase initial).toNat + (index * stride + 88) < 2^64 by omega)]
    omega
  have rightValid : (Region.mk (candidateBase initial + 16) (Discv5.Requirements.PrefixEqual.ARM64.count child)).Valid := by
    have fit := entry.candidateValid
    change (candidateBase initial + 16#64).toNat + Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 2^64
    rw [BitVec.toNat_add_of_lt (show (candidateBase initial).toNat + (16#64).toNat < 2^64 by
      change (candidateBase initial).toNat + 16 < 2^64; omega)]
    change (candidateBase initial).toNat + 16 + Discv5.Requirements.PrefixEqual.ARM64.count child ≤ 2^64
    omega
  have returned : Discv5.Requirements.PrefixEqual.ARM64.returnPC child = sitePC initial.pc 42 :=
    write_same s 30 _ _ (by decide)
  have resume := resume_grant entry .subnetPrefix cursor
  refine ⟨?_, ?_, cursor.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [facts.1, facts.2.1]; exact prefix_image_spill entry
  · change (Region.mk child.pc 80).Valid
    rw [facts.1]; exact prefix_code_valid entry
  · unfold Discv5.Requirements.PrefixEqual.ARM64.leftExtent
    rw [facts.2.2.1]; exact leftValid
  · unfold Discv5.Requirements.PrefixEqual.ARM64.rightExtent
    rw [facts.2.2.2]; exact rightValid
  · intro i hi
    change i < Discv5.Requirements.PrefixEqual.ARM64.count child at hi
    change child.mem.canRead (Discv5.Requirements.PrefixEqual.ARM64.left child + BitVec.ofNat 64 i) 1 = true
    rw [facts.2.1, facts.2.2.1]
    change (spilled initial).canRead (slotBase initial index + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) 1 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_read entry listed (off := 88 + i) (width := 1) (by change 88 + i + 1 ≤ 448; omega)
  · intro i hi
    change i < Discv5.Requirements.PrefixEqual.ARM64.count child at hi
    rw [facts.2.1, facts.2.2.2]
    have readable := spill_read entry candValid (entry.separateFrame (candidateLoan initial) (by simp))
      entry.candidateRead (off := 8 + i) (width := 1) (by change 8 + i + 1 ≤ 24; omega)
    change (spilled initial).canRead (candidateBase initial + 8#64 + BitVec.ofNat 64 (8 + i)) 1 = true at readable
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (candidateBase initial) 8#64 8#64] at readable
    exact readable
  · change s.sp.toNat % 16 = 0
    rw [cursor.sp]; exact stack_aligned entry
  · rw [returned]; exact resume.1
  · rw [returned]; exact resume.2
  · intro site
    rw [returned, facts.1]
    exact resume_outside_prefix entry .subnetPrefix site

theorem slot_prefix_expected {initial s : State} (entry : Entry initial) (cursor : Cursor initial 41 s)
    {index : Nat} (listed : index < slots)
    (left : s.readReg64 .x0 = slotBase initial index + 0x58)
    (right : s.readReg64 .x1 = candidateBase initial + 16)
    (bits : (s.readReg64 .x2).toNat = (policy initial).prefix (candidate initial)) :
    Discv5.Requirements.PrefixEqual.ARM64.referenceResult (enterCall initial s .subnetPrefix) =
      Discv5.Reference.prefixEqual (slot initial index).endpoint.byte (candidate initial).byte
        ((policy initial).prefix (candidate initial)) := by
  let child := enterCall initial s .subnetPrefix
  have l : Discv5.Requirements.PrefixEqual.ARM64.left child = slotBase initial index + 0x58 :=
    (write_other _ _ _ _ _ (by decide)).trans left
  have r : Discv5.Requirements.PrefixEqual.ARM64.right child = candidateBase initial + 16 :=
    (write_other _ _ _ _ _ (by decide)).trans right
  have len : Discv5.Requirements.PrefixEqual.ARM64.bits child = (policy initial).prefix (candidate initial) :=
    (congrArg BitVec.toNat (write_other _ _ _ _ _ (by decide))).trans bits
  have mem : child.mem = spilled initial := cursor.mem
  change Discv5.Reference.prefixEqual
    (fun i => child.mem.read8 (Discv5.Requirements.PrefixEqual.ARM64.left child + BitVec.ofNat 64 i))
    (fun i => child.mem.read8 (Discv5.Requirements.PrefixEqual.ARM64.right child + BitVec.ofNat 64 i))
    (Discv5.Requirements.PrefixEqual.ARM64.bits child) = _
  rw [l, r, len, mem]
  have fits : Discv5.Reference.prefixBytes ((policy initial).prefix (candidate initial)) ≤ 16 :=
    prefixBytes_within _ entry.prefixFits
  apply prefix_agrees
  · intro i hi; exact prefix_byte_left entry listed (by omega)
  · intro i hi; exact prefix_byte_right entry (by omega)

end Discv5.IPFits.ARM64
