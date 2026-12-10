import Proofs.Discv5SessionPutARM64ReturnABI
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

structure ReturnRaw (s t : State) : Prop where
  pc : t.pc = (finalWriteMem s).read64 (s.sp+8#64)
  sp : t.sp = s.sp+96#64
  fp : t.readReg64 (.gpr 29) = (finalWriteMem s).read64 s.sp
  r19 : t.readReg64 (.gpr 19) = (finalWriteMem s).read64 (s.sp+16#64)
  r20 : t.readReg64 (.gpr 20) = (finalWriteMem s).read64 (s.sp+24#64)
  r21 : t.readReg64 (.gpr 21) = (finalWriteMem s).read64 (s.sp+32#64)
  r22 : t.readReg64 (.gpr 22) = (finalWriteMem s).read64 (s.sp+40#64)
  r23 : t.readReg64 (.gpr 23) = (finalWriteMem s).read64 (s.sp+48#64)
  r24 : t.readReg64 (.gpr 24) = (finalWriteMem s).read64 (s.sp+56#64)
  r25 : t.readReg64 (.gpr 25) = (finalWriteMem s).read64 (s.sp+64#64)
  r26 : t.readReg64 (.gpr 26) = (finalWriteMem s).read64 (s.sp+72#64)
  r27 : t.readReg64 (.gpr 27) = (finalWriteMem s).read64 (s.sp+80#64)
  r28 : t.readReg64 (.gpr 28) = (finalWriteMem s).read64 (s.sp+88#64)

theorem return_raw_abi (s initial t : State) (raw : ReturnRaw s t) (original : SavedOriginal s initial)
    (apart : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)) :
    t.pc = initial.readReg64 .lr ∧ t.sp = initial.sp ∧
      t.readReg64 (.gpr 29) = initial.readReg64 (.gpr 29) ∧
      ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨
        r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r) := by
  have words := final_write_saved_words s apart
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
  refine ⟨raw.pc.trans (w1.trans original.lr),raw.sp.trans original.sp,raw.fp.trans (w0.trans original.fp),?_⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact raw.r19.trans (w2.trans original.r19)
  · exact raw.r20.trans (w3.trans original.r20)
  · exact raw.r21.trans (w4.trans original.r21)
  · exact raw.r22.trans (w5.trans original.r22)
  · exact raw.r23.trans (w6.trans original.r23)
  · exact raw.r24.trans (w7.trans original.r24)
  · exact raw.r25.trans (w8.trans original.r25)
  · exact raw.r26.trans (w9.trans original.r26)
  · exact raw.r27.trans (w10.trans original.r27)
  · exact raw.r28.trans (w11.trans original.r28)
end Discv5.SessionPut.ARM64
