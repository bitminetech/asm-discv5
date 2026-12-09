import Proofs.Discv5CandidateInsertX86_64FindReject
import Proofs.Discv5CandidateInsertX86_64Reference

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (offset_in)

def candidateQuery (s : Cpu) (k : Nat) : BitVec 8 := s.mem.read (node s + BitVec.ofNat 64 k)
def candidateSlot (s : Cpu) (i k : Nat) : BitVec 8 := s.mem.read (slot s i + BitVec.ofNat 64 k)
def candidateResult (s : Cpu) : BitVec 64 := Discv5.Reference.CandidateFind.result (lookup s) (candidateQuery s) (candidateSlot s) (count s)

theorem Frame.slotByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {i k : Nat} (hi : i < count s) (hk : k < 32) :
    m.read (slot s i + BitVec.ofNat 64 k) = s.mem.read (slot s i + BitVec.ofNat 64 k) := by
  apply frame.lookupByte entry
  have indexBound : 56 + i * 112 + k < lookupSize := by
    have limit := entry.countLimit
    unfold capacity Discv5.Reference.CandidateFind.capacity at limit
    unfold lookupSize arrayOffset Discv5.Reference.CandidateFind.capacity slotSize
    omega
  have addr : slot s i + BitVec.ofNat 64 k = lookup s + BitVec.ofNat 64 (56 + i * 112 + k) := by
    simp only [slot, slotAddress, arrayOffset, slotSize, BitVec.ofNat_add, BitVec.add_assoc]
  rw [addr]
  exact offset_in entry.lookupValid indexBound

theorem findReference {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    Discv5.Reference.CandidateFind.result
      (Discv5.CandidateFind.X86_64.lookup (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.request (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.slotData (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.count (enteredFind initial s)) = candidateResult initial := by
  let entered := enteredFind initial s
  have frame := (enter_find entry ready).2.1.outside
  have lookupEq : Discv5.CandidateFind.X86_64.lookup entered = lookup initial := ready.left
  have needleEq : Discv5.CandidateFind.X86_64.needle entered = node initial := ready.right
  have countEq : Discv5.CandidateFind.X86_64.count entered = count initial := by
    change ((entered.mem.readSize .q (s.regs.rdi + 48#64)).toNat) = _
    rw [ready.left]
    change ((entered.mem.readSize .q (countAddress initial)).toNat) = _
    rw [frame.countWord entry]
    rfl
  have queryEq : ∀ k < 32, Discv5.CandidateFind.X86_64.request entered k = candidateQuery initial k := by
    intro k hk
    change entered.mem.read (s.regs.rsi + BitVec.ofNat 64 k) = _
    rw [ready.right]
    exact frame.nodeByte entry k hk
  have slotEq : ∀ i < count initial, ∀ k < 32,
      Discv5.CandidateFind.X86_64.slotData entered i k = candidateSlot initial i k := by
    intro i hi k hk
    change entered.mem.read (slotAddress s.regs.rdi i + BitVec.ofNat 64 k) = _
    rw [ready.left]
    exact frame.slotByte entry hi hk
  have sameMatch : ∀ i < count initial,
      idMatches (Discv5.CandidateFind.X86_64.request entered)
        (Discv5.CandidateFind.X86_64.slotData entered) i = idMatches (candidateQuery initial) (candidateSlot initial) i := by
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [idMatches, beq_iff_eq, identifierSize]
    change (Discv5.Reference.byteEqual (Discv5.CandidateFind.X86_64.slotData entered i) (Discv5.CandidateFind.X86_64.request entered) 32 = 1) ↔
      (Discv5.Reference.byteEqual (candidateSlot initial i) (candidateQuery initial) 32 = 1)
    rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
    apply forall_congr'
    intro k
    constructor <;> intro equal within
    · rw [← queryEq k within, ← slotEq i hi k within]
      exact equal within
    · rw [queryEq k within, slotEq i hi k within]
      exact equal within
  have congr : ∀ xs : List Nat, (∀ i ∈ xs, i < count initial) →
      xs.find? (idMatches (Discv5.CandidateFind.X86_64.request entered) (Discv5.CandidateFind.X86_64.slotData entered)) =
      xs.find? (idMatches (candidateQuery initial) (candidateSlot initial)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro bounded
      simp only [List.find?_cons, sameMatch i (bounded i (by simp))]
      rw [ih (fun k h => bounded k (by simp [h]))]
  unfold candidateResult Discv5.Reference.CandidateFind.result Discv5.Reference.CandidateFind.find
  rw [lookupEq, countEq, congr _ (fun i h => List.mem_range.mp h)]

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

theorem duplicateFromEntry {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (present : candidateResult initial ≠ 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨e, _, callee, post, _, _⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have unmatched : EqualBranched initial b false := by simpa [different] using split
  obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
  have candidatePresent : Discv5.Reference.CandidateFind.result
      (Discv5.CandidateFind.X86_64.lookup (enteredFind initial f))
      (Discv5.CandidateFind.X86_64.request (enteredFind initial f))
      (Discv5.CandidateFind.X86_64.slotData (enteredFind initial f))
      (Discv5.CandidateFind.X86_64.count (enteredFind initial f)) ≠ 0#64 := by
    rw [findReference entry findReady]
    exact present
  obtain ⟨t, _, tail, abi, memory, stable, result⟩ := duplicateRejected entry findReady candidatePresent
  exact ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
      (NativeTrace.ofReplay call)).append callee).append
        ((NativeTrace.ofReplay (branch.append setupFind)).append tail), abi, memory, stable, result⟩

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline Discv5.Reference.CandidateFind

theorem candidate_present_known {s : Cpu} (present : candidateResult s ≠ 0#64) :
    alreadyKnown (readNode s.mem (node s)) (active s s) = true := by
  unfold candidateResult Discv5.Reference.CandidateFind.result at present
  cases found : Discv5.Reference.CandidateFind.find (candidateQuery s) (candidateSlot s) (count s) with
  | none => simp only [found, Option.map_none, Option.getD_none] at present; exact (present rfl).elim
  | some i =>
    have hit : (List.range (count s)).find? (idMatches (candidateQuery s) (candidateSlot s)) = some i := found
    have member := List.mem_of_find?_eq_some hit
    have matchId := List.find?_some hit
    have ids : identifier s.mem (slot s i) = identifier s.mem (node s) := by
      have equals : Discv5.Reference.byteEqual (candidateSlot s i) (candidateQuery s) 32 = 1 := by
        have v : Discv5.Reference.byteEqual (candidateSlot s i) (candidateQuery s) 32 = 1#64 := by
          simpa [idMatches, identifierSize] using matchId
        exact v
      unfold candidateSlot candidateQuery at equals
      rw [compare_id] at equals
      split at equals <;> simp_all
    unfold alreadyKnown active
    apply List.any_eq_true.mpr
    refine ⟨readSlot s s i, ?_, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨i, member, rfl⟩
    · change (identifier s.mem (slot s i) == identifier s.mem (node s)) = true
      simp [ids]

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline Discv5.Reference.CandidateFind

theorem candidate_slot_nonzero {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat}
    (hi : i < count s) : slot s i ≠ 0#64 := by
  have limit := entry.countLimit
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have off : 56 + i * 112 < Discv5.Reference.CandidateFind.lookupSize := by
    unfold capacity Discv5.Reference.CandidateFind.capacity at limit
    unfold Discv5.Reference.CandidateFind.lookupSize arrayOffset Discv5.Reference.CandidateFind.capacity slotSize
    omega
  intro zero
  have value := congrArg BitVec.toNat zero
  change (lookup s + BitVec.ofNat 64 (56 + i * 112)).toNat = _ at value
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at value
  simp only [BitVec.toNat_ofNat] at value
  omega

theorem candidate_known_present {a : Authority} {s : Cpu} (entry : Entry a s)
    (known : alreadyKnown (readNode s.mem (node s)) (active s s) = true) : candidateResult s ≠ 0#64 := by
  unfold alreadyKnown active at known
  obtain ⟨peer, member, id⟩ := List.any_eq_true.mp known
  obtain ⟨i, index, rfl⟩ := List.mem_map.mp member
  have hi : i < count s := List.mem_range.mp index
  have ids : identifier s.mem (slot s i) = identifier s.mem (node s) := by
    change (identifier s.mem (slot s i) == identifier s.mem (node s)) = true at id
    exact beq_iff_eq.mp id
  have matched : idMatches (candidateQuery s) (candidateSlot s) i = true := by
    unfold idMatches identifierSize candidateQuery candidateSlot
    rw [compare_id]
    simp [ids]
  have foundSome : Discv5.Reference.CandidateFind.find (candidateQuery s) (candidateSlot s) (count s) ≠ none := by
    intro absent
    have no := List.find?_eq_none.mp absent i index
    exact no matched
  cases found : Discv5.Reference.CandidateFind.find (candidateQuery s) (candidateSlot s) (count s) with
  | none => exact (foundSome found).elim
  | some j =>
    have member := List.mem_of_find?_eq_some found
    have hj : j < count s := List.mem_range.mp member
    unfold candidateResult Discv5.Reference.CandidateFind.result
    rw [found]
    exact candidate_slot_nonzero entry hj

end Discv5.CandidateInsert.X86_64
