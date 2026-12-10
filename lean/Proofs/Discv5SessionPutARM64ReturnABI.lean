import Proofs.Discv5SessionPutARM64CopyReturn
import Proofs.Discv5SessionPutARM64WriteFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

structure SavedOriginal (s initial : State) : Prop where
  sp : s.sp + 96#64 = initial.sp
  fp : s.mem.read64 s.sp = initial.readReg64 (.gpr 29)
  lr : s.mem.read64 (s.sp+8#64) = initial.readReg64 .lr
  r19 : s.mem.read64 (s.sp+16#64) = initial.readReg64 (.gpr 19)
  r20 : s.mem.read64 (s.sp+24#64) = initial.readReg64 (.gpr 20)
  r21 : s.mem.read64 (s.sp+32#64) = initial.readReg64 (.gpr 21)
  r22 : s.mem.read64 (s.sp+40#64) = initial.readReg64 (.gpr 22)
  r23 : s.mem.read64 (s.sp+48#64) = initial.readReg64 (.gpr 23)
  r24 : s.mem.read64 (s.sp+56#64) = initial.readReg64 (.gpr 24)
  r25 : s.mem.read64 (s.sp+64#64) = initial.readReg64 (.gpr 25)
  r26 : s.mem.read64 (s.sp+72#64) = initial.readReg64 (.gpr 26)
  r27 : s.mem.read64 (s.sp+80#64) = initial.readReg64 (.gpr 27)
  r28 : s.mem.read64 (s.sp+88#64) = initial.readReg64 (.gpr 28)

theorem write_through_return_abi {base stop : Address} {s initial : State}
    (ready : WriteReady base stop s) (running : s.status = .Running) (pc : s.pc = sitePC base (43 : Site))
    (original : SavedOriginal s initial)
    (apart : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8
        (s.sp + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)) :
    ∃ t trace, Replay base stop s trace t ∧ t.pc = initial.readReg64 .lr ∧ t.sp = initial.sp ∧
      t.readReg64 (.gpr 29) = initial.readReg64 (.gpr 29) ∧
      t.readReg64 (.gpr 19) = initial.readReg64 (.gpr 19) ∧ t.readReg64 (.gpr 20) = initial.readReg64 (.gpr 20) ∧
      t.readReg64 (.gpr 21) = initial.readReg64 (.gpr 21) ∧ t.readReg64 (.gpr 22) = initial.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = initial.readReg64 (.gpr 23) ∧ t.readReg64 (.gpr 24) = initial.readReg64 (.gpr 24) ∧
      t.readReg64 (.gpr 25) = initial.readReg64 (.gpr 25) ∧ t.readReg64 (.gpr 26) = initial.readReg64 (.gpr 26) ∧
      t.readReg64 (.gpr 27) = initial.readReg64 (.gpr 27) ∧ t.readReg64 (.gpr 28) = initial.readReg64 (.gpr 28) := by
  obtain ⟨second,counter,clock,marker,saved⟩ := write_stage_loans s ready.rd2 ready.rd3 ready.wr2 ready.wr3 ready.counter ready.clock ready.marker ready.saved
  obtain ⟨trace,t,run,tpc,tsp,_,_,_,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ :=
    keys_counter_marker_return ready.loaded running pc ready.stops ready.rd0 ready.rd1 ready.wr0 ready.wr1 second counter clock marker ready.separate ready.aligned saved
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
  exact ⟨t,trace,run,tpc.trans (w1.trans original.lr),tsp.trans original.sp,
    fp.trans (w0.trans original.fp),r19.trans (w2.trans original.r19),r20.trans (w3.trans original.r20),
    r21.trans (w4.trans original.r21),r22.trans (w5.trans original.r22),r23.trans (w6.trans original.r23),
    r24.trans (w7.trans original.r24),r25.trans (w8.trans original.r25),r26.trans (w9.trans original.r26),
    r27.trans (w10.trans original.r27),r28.trans (w11.trans original.r28)⟩
end Discv5.SessionPut.ARM64
