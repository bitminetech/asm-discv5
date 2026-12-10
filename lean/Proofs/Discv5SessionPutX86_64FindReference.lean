import Proofs.Discv5SessionPutX86_64FindInvoke
import Proofs.Discv5IPLANX86_64Memory

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline

theorem byteEqual_bounded (a b c d : Nat → BitVec 8) (n : Nat)
    (left : ∀ i < n, a i = c i) (right : ∀ i < n, b i = d i) :
    Discv5.Reference.byteEqual a b n = Discv5.Reference.byteEqual c d n := by
  unfold Discv5.Reference.byteEqual
  congr 1
  apply propext
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor <;> intro h i hi
  · rw [← left i hi, ← right i hi]; exact h i hi
  · rw [left i hi, right i hi]; exact h i hi

theorem qualifies_bounded (needle endpoint needle' endpoint' : Nat → BitVec 8)
    (a b : Discv5.SessionFind.Slot)
    (marker : a.marker = b.marker)
    (ids : ∀ i < 32, a.identifier i = b.identifier i)
    (eps : ∀ i < 32, a.endpoint i = b.endpoint i)
    (ni : ∀ i < 32, needle i = needle' i)
    (ep : ∀ i < 32, endpoint i = endpoint' i) :
    Discv5.SessionFind.qualifies needle endpoint a =
      Discv5.SessionFind.qualifies needle' endpoint' b := by
  unfold Discv5.SessionFind.qualifies
  simp only [Discv5.SessionFind.identifierSize, Discv5.SessionFind.endpointSize]
  rw [marker, byteEqual_bounded _ _ _ _ _ ids ni, byteEqual_bounded _ _ _ _ _ eps ep]

theorem search_bounded (slots slots' : Nat → Discv5.SessionFind.Slot)
    (needle endpoint needle' endpoint' : Nat → BitVec 8)
    (start remaining : Nat)
    (same : ∀ j, start ≤ j → j < start + remaining →
      (slots j).marker = (slots' j).marker ∧
      (∀ i < 32, (slots j).identifier i = (slots' j).identifier i) ∧
      (∀ i < 32, (slots j).endpoint i = (slots' j).endpoint i))
    (ni : ∀ i < 32, needle i = needle' i)
    (ep : ∀ i < 32, endpoint i = endpoint' i) :
    Discv5.SessionFind.search slots needle endpoint start remaining =
      Discv5.SessionFind.search slots' needle' endpoint' start remaining := by
  induction remaining generalizing start with
  | zero => rfl
  | succ n ih =>
    have fields := same start (by omega) (by omega)
    have q := qualifies_bounded needle endpoint needle' endpoint' (slots start) (slots' start)
      fields.1 fields.2.1 fields.2.2 ni ep
    simp only [Discv5.SessionFind.search, q]
    split
    · rfl
    · apply ih
      intro j lo hi
      exact same j (by omega) (by omega)


def SpillApart (s : Cpu) (q : Address) : Prop :=
  ∀ k < 8, ∀ j < 8, q ≠ Discv5.Bucket.X86_64.spillAddress s (k + 1) + BitVec.ofNat 64 j

theorem find_input_word (s : Cpu) (q : Address)
    (apart : ∀ i < 8, SpillApart s (q + BitVec.ofNat 64 i)) :
    (findInput s).mem.readSize .q q = s.mem.readSize .q q := by
  unfold Mem.readSize
  apply Discv5.IPLAN.X86_64.readN_eq
  intro i hi
  exact find_input_read_away s _ (apart i hi)

theorem find_result_original (s : Cpu)
    (ctx : ∀ i < 8, SpillApart s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i))
    (id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i))
    (slots : ∀ j < 256, ∀ i < 72,
      SpillApart s (Discv5.SessionFind.X86_64.slotAddress
        (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i)) :
    Discv5.SessionFind.X86_64.resultAddress (findInput s) =
      Discv5.SessionFind.X86_64.resultAddress s := by
  let f := findInput s
  have regs := find_input_registers s
  have context : Discv5.SessionFind.X86_64.context f = Discv5.SessionFind.X86_64.context s := by
    simp [Discv5.SessionFind.X86_64.context, f, regs.2.1]
  have needle : Discv5.SessionFind.X86_64.needle f = Discv5.SessionFind.X86_64.needle s := by
    simp [Discv5.SessionFind.X86_64.needle, f, regs.2.2.1]
  have endpoint : Discv5.SessionFind.X86_64.endpoint f = Discv5.SessionFind.X86_64.endpoint s := by
    simp [Discv5.SessionFind.X86_64.endpoint, f, regs.2.2.2.1]
  have table : Discv5.SessionFind.X86_64.table f = Discv5.SessionFind.X86_64.table s := by
    unfold Discv5.SessionFind.X86_64.table
    rw [context, find_input_word s _ ctx]
  have fields : ∀ j, 0 ≤ j → j < 0 + 256 →
      (Discv5.SessionFind.X86_64.slotData f j).marker = (Discv5.SessionFind.X86_64.slotData s j).marker ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData f j).identifier i = (Discv5.SessionFind.X86_64.slotData s j).identifier i) ∧
      (∀ i < 32, (Discv5.SessionFind.X86_64.slotData f j).endpoint i = (Discv5.SessionFind.X86_64.slotData s j).endpoint i) := by
    intro j _ bound
    have bound' : j < 256 := by omega
    unfold Discv5.SessionFind.X86_64.slotData
    simp only [table]
    constructor
    · apply find_input_word
      intro i hi
      have h := slots j bound' (64 + i) (by omega)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
    constructor
    · intro i hi
      apply find_input_read_away
      simpa using slots j bound' i (by omega)
    · intro i hi
      apply find_input_read_away
      have h := slots j bound' (32 + i) (by omega)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  have ids : ∀ i < 32, Discv5.SessionFind.X86_64.request f i = Discv5.SessionFind.X86_64.request s i := by
    intro i hi
    unfold Discv5.SessionFind.X86_64.request
    rw [needle]
    exact find_input_read_away s _ (id i hi)
  have eps : ∀ i < 32, Discv5.SessionFind.X86_64.endpointBytes f i = Discv5.SessionFind.X86_64.endpointBytes s i := by
    intro i hi
    unfold Discv5.SessionFind.X86_64.endpointBytes
    rw [endpoint]
    exact find_input_read_away s _ (ep i hi)
  have result := search_bounded (Discv5.SessionFind.X86_64.slotData f)
    (Discv5.SessionFind.X86_64.slotData s) (Discv5.SessionFind.X86_64.request f)
    (Discv5.SessionFind.X86_64.endpointBytes f) (Discv5.SessionFind.X86_64.request s)
    (Discv5.SessionFind.X86_64.endpointBytes s) 0 256 fields ids eps
  unfold Discv5.SessionFind.X86_64.resultAddress Discv5.SessionFind.reference
  rw [table]
  simpa [f, Discv5.SessionFind.slotCount] using congrArg
    (fun x => (x.map (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s))).getD 0) result

end Discv5.SessionPut.X86_64
