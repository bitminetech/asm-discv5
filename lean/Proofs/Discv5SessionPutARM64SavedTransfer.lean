import Proofs.Discv5SessionPutARM64ReturnABI
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem read64_cells_same {m n : Memory} {a : Address}
    (agree : ∀ k < 8, n.cells (a+BitVec.ofNat 64 k) = m.cells (a+BitVec.ofNat 64 k)) :
    n.read64 a = m.read64 a := by
  simp only [Memory.read64, Memory.read8]
  rw [agree 0 (by decide), agree 1 (by decide), agree 2 (by decide), agree 3 (by decide),
    agree 4 (by decide), agree 5 (by decide), agree 6 (by decide), agree 7 (by decide)]

theorem saved_original_transfer {initial before after : State} (saved : SavedOriginal before initial)
    (sp : after.sp = before.sp)
    (same : ∀ j < 12, ∀ k < 8, after.mem.cells (before.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) =
      before.mem.cells (before.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)) : SavedOriginal after initial := by
  have words : ∀ j < 12, after.mem.read64 (before.sp+BitVec.ofNat 64 (8*j)) = before.mem.read64 (before.sp+BitVec.ofNat 64 (8*j)) := by
    intro j hj; exact read64_cells_same (same j hj)
  have w0 := words 0 (by decide)
  have w1 := words 1 (by decide)
  have w2 := words 2 (by decide)
  have w3 := words 3 (by decide)
  have w4 := words 4 (by decide)
  have w5 := words 5 (by decide)
  have w6 := words 6 (by decide)
  have w7 := words 7 (by decide)
  have w8 := words 8 (by decide)
  have w9 := words 9 (by decide)
  have w10 := words 10 (by decide)
  have w11 := words 11 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [sp]
  · exact saved.sp
  · exact w0.trans saved.fp
  · exact w1.trans saved.lr
  · exact w2.trans saved.r19
  · exact w3.trans saved.r20
  · exact w4.trans saved.r21
  · exact w5.trans saved.r22
  · exact w6.trans saved.r23
  · exact w7.trans saved.r24
  · exact w8.trans saved.r25
  · exact w9.trans saved.r26
  · exact w10.trans saved.r27
  · exact w11.trans saved.r28
end Discv5.SessionPut.ARM64
