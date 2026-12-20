import Equal.Discv5RLPBytesRISCV64

noncomputable section

namespace Discv5.RecordBuild.RISCV64
open Discv5.RLPBytes.RISCV64
open Discv5.Copy.RISCV64 (Placement)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

/-- A failed size check can discard a valid signature. Its byte values need
    not be public. Retain every instruction fetch and data address. -/
def byteAccess (a : Access) :=
  (a.pc, a.granules, a.read, a.write.map Prod.fst)

private theorem copy_access (base p q : BitVec 64) (xs ys : List (BitVec 8))
    (size : xs.length = ys.length) :
    (copyTrace base p q xs).map byteAccess =
      (copyTrace base p q ys).map byteAccess := by
  induction xs generalizing p q ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases size
  | cons x xs ih =>
    cases ys with
    | nil => cases size
    | cons y ys =>
      have rest := ih (p + 1#64) (q + 1#64) ys (Nat.succ.inj size)
      simp only [copyTrace,List.map_append,List.map_cons,rest]
      rfl

theorem signature_access {l k : Placement} {base : BitVec 64} {s t u v : Machine} {xs ys : List Access}
    (one : Entry l s base) (two : Entry k t base)
    (left : Completed l base s u xs) (right : Completed k base t v ys)
    (out : pointer s = pointer t) (input : source s = source t)
    (len : inputValue s = 64#64) (len' : inputValue t = 64#64) :
    xs.map byteAccess = ys.map byteAccess := by
  have same : (dataBytes l s).length = (dataBytes k t).length := by rw [data_length,data_length,len,len']
  have neq : (64#64) ≠ 1#64 := by decide
  rw [(completed_facts one left).1,(completed_facts two right).1]
  simp only [callTrace,out,input,len,len',neq,false_and,if_false,List.map_append]
  rw [copy_access _ _ _ _ _ same]

theorem signature_encoding (layout : Placement) {s : Machine} (len : inputValue s = 64#64) :
    result layout s = [0xb8#8, 0x40#8] ++ dataBytes layout s ∧
    (result layout s).length = 66 := by
  have nonliteral : ¬ literal layout s := fun h => (by decide : (64#64) ≠ 1#64) (len.symm.trans h.1)
  rw [general_result nonliteral,len,show Discv5.RLPBytes.header 64#64 = [0xb8#8, 0x40#8] by decide +kernel]
  rw [List.length_append,data_length,len]
  exact ⟨rfl,rfl⟩

end Discv5.RecordBuild.RISCV64
