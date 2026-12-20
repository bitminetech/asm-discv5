import Equal.Discv5RLPBytesX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.RLPBytes.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

/-- A failed size check can discard a valid signature. Its byte values need
    not be public. Retain every instruction fetch and data address. -/
def byteAccess (a : Access) :=
  (a.ip, a.width, a.read, a.write.map Prod.fst)

private theorem copy_access (base p q stack : BitVec 64) (xs ys : List (BitVec 8))
    (size : xs.length = ys.length) :
    (copyTrace base p q stack xs).map byteAccess =
      (copyTrace base p q stack ys).map byteAccess := by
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
      simp only [copyTrace,List.map_cons,rest]
      rfl

theorem signature_access {a b : Authority} {s t u v : Cpu} {xs ys : List Access}
    (one : Entry a s) (two : Entry b t)
    (left : Completed s u xs) (right : Completed t v ys)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (out : dst s = dst t) (input : src s = src t)
    (len : length s = 64#64) (len' : length t = 64#64) :
    xs.map byteAccess = ys.map byteAccess := by
  have same : (dataBytes s).length = (dataBytes t).length := by rw [data_length,data_length,len,len']
  have neq : (64#64) ≠ 1#64 := by decide
  rw [(completed_facts one left).1,(completed_facts two right).1]
  simp only [callTrace,pc,sp,out,input,len,len',neq,false_and,if_false,List.map_append]
  rw [copy_access _ _ _ _ _ _ same]

theorem signature_encoding {s : Cpu} (len : length s = 64#64) :
    result s = [0xb8#8, 0x40#8] ++ dataBytes s ∧
    (result s).length = 66 := by
  have nonliteral : ¬ literal s := fun h => (by decide : (64#64) ≠ 1#64) (len.symm.trans h.1)
  rw [general_result nonliteral,len,show Discv5.RLPBytes.header 64#64 = [0xb8#8, 0x40#8] by decide +kernel]
  rw [List.length_append,data_length,len]
  exact ⟨rfl,rfl⟩

end Discv5.RecordBuild.X86_64
