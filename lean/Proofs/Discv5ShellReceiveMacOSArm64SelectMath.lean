import Proofs.Discv5ShellReceiveMacOSArm64PairReceive
import Proofs.Discv5ENRTextDecodeARM64Step

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

open Discv5.ENRTextDecode.ARM64 (compare_cc32 add32)

theorem unsigned_hi (x y : BitVec 32) :
    ConditionHolds .HI (AddWithCarry32 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  let flags := (AddWithCarry32 x (~~~y) true).2
  have less : (!flags.c) = decide (x.toNat < y.toNat) := compare_cc32 x y
  have equal : flags.z = decide (x = y) := Discv5.IPLAN.ARM64.cmp32_eq x y
  change (flags.c && !flags.z) = _
  rw [← Bool.not_not flags.c,less,equal]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨ge,ne⟩
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt ge) (fun eq => ne (BitVec.eq_of_toNat_eq eq.symm))
  · intro lt
    exact ⟨Nat.not_lt_of_ge (Nat.le_of_lt lt),fun eq => by rw [eq] at lt; omega⟩

theorem shift_index (v : Address) (x : BitVec 32) :
    evalBitfield .W32 .UBFM v (x.zeroExtend 64) 5 31 = (x >>> 5).zeroExtend 64 := by
  have same : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp [evalBitfield,same,BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have bound := x.isLt
  omega

def highFD (x y : BitVec 32) := if y.toNat < x.toNat then x else y

theorem high_nat (x y : BitVec 32) : (highFD x y).toNat = max x.toNat y.toNat := by
  unfold highFD
  split <;> omega

theorem alloc_count (x y : BitVec 32) :
    (((highFD x y >>> 5) + 1).zeroExtend 64) = BitVec.ofNat 64 (selectWords x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,selectWords,high_nat]
  change ((max x.toNat y.toNat / 32 + 1) % 2^32) % 2^64 = _
  have := x.isLt
  have := y.isLt
  omega

def chooseFD : Instr := .condSelect .W32 .CSEL (.gpr 24) (.gpr 9) (.gpr 10) .HI
def cmpFD : Instr := .addSubShift .W32 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0

theorem choose_fd (base : Address) (s : State) (x y : BitVec 32)
    (left : s.readReg32 (.gpr 9) = x) (right : s.readReg32 (.gpr 10) = y) :
    let t := (linkedProgram base).evalInst cmpFD s
    (linkedProgram base).evalInst chooseFD t =
      (t.writeReg .W32 (.gpr 24) ((highFD x y).zeroExtend 64)).advancePC := by
  let t := (linkedProgram base).evalInst cmpFD s
  have cond : ConditionHolds .HI t.pstate = decide (y.toNat < x.toNat) := by
    have effect : t.pstate = (AddWithCarry32 (s.readReg32 (.gpr 9))
        (~~~(s.readReg32 (.gpr 10))) true).2 := by
      simp [t,cmpFD,Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,shiftVal,
        shift32,State.advancePC,State.writeReg,State.writeReg64,BitVec.shiftLeft_zero,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
      rfl
    rw [effect,left,right,unsigned_hi]
  have a : t.readReg .W32 (.gpr 9) = x.zeroExtend 64 := by rw [← left];rfl
  have b : t.readReg .W32 (.gpr 10) = y.zeroExtend 64 := by rw [← right];rfl
  change (t.writeReg .W32 (.gpr 24)
    (if ConditionHolds .HI t.pstate then t.readReg .W32 (.gpr 9) else t.readReg .W32 (.gpr 10))).advancePC = _
  rw [cond,a,b]
  unfold highFD
  simp only [decide_eq_true_eq]
  split <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
