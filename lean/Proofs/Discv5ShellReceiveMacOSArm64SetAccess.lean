import Proofs.Discv5ShellReceiveMacOSArm64SetMask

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

variable {p : Address} {x y : BitVec 32} {m n : Memory}

def setMode : AddrMode := .RegOffset (.gpr 11) (.gpr 10) .UXTW 2

theorem set_address (ptr : s.readReg64 (.gpr 11) = p) (word : s.readReg32 (.gpr 10) = x >>> 5) :
    (evalAddrMode s setMode).1 = setAddress p (x.toNat/32) := by
  change s.readReg64 (.gpr 11) + ((s.readReg32 (.gpr 10)).zeroExtend 64 <<< 2) = _
  rw [ptr,word]
  let index := x >>> 5
  have scale : (index.zeroExtend 64 <<< 2) = BitVec.ofNat 64 (4 * (x.toNat / 32)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := index.isLt; omega : index.toNat < 2^64)]
    rw [show index.toNat = x.toNat / 32 by simp [index,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]]
    simp [Nat.shiftLeft_eq,Nat.mul_comm]
  exact congrArg (p + ·) scale

theorem set_store (base : Address) (i : BitVec 5) (ptr : s.readReg64 (.gpr 11) = p)
    (word : s.readReg32 (.gpr 10) = x >>> 5)
    (write : s.mem.canWrite (setAddress p (x.toNat/32)) 4 = true) :
    (linkedProgram base).evalInst (.str .W32 (.gpr i) setMode) s =
      (s.setMem (putSet s.mem p (x.toNat/32) (s.readReg32 (.gpr i)))).advancePC := by
  have addr := set_address ptr word
  change (if !(s.mem.canWrite (evalAddrMode s setMode).1 4) then _ else _) = _
  rw [addr,write]
  change (s.setMem (s.mem.write32 (evalAddrMode s setMode).1 (s.readReg32 (.gpr i)))).advancePC = _
  rw [addr]; rfl

theorem set_load (base : Address) (i : BitVec 5) (ptr : s.readReg64 (.gpr 11) = p)
    (word : s.readReg32 (.gpr 10) = x >>> 5)
    (read : s.mem.canRead (setAddress p (x.toNat/32)) 4 = true) :
    (linkedProgram base).evalInst (.ldr .W32 .W32 false (.gpr i) setMode) s =
      put32 s i (readSet s.mem p (x.toNat/32)) := by
  have addr := set_address ptr word
  change (if !(s.mem.canRead (evalAddrMode s setMode).1 4) then _ else _) = _
  rw [addr,read]
  change put32 s i (s.mem.read32 (evalAddrMode s setMode).1) = _
  rw [addr]; rfl

def combineSet : Instr := .logicalShift .W32 .ORR (.gpr 13) (.gpr 13) (.gpr 12) .LSL 0

theorem combine_word (base : Address) (s : State) :
    (linkedProgram base).evalInst combineSet s =
      put32 s 13 (s.readReg32 (.gpr 13) ||| s.readReg32 (.gpr 12)) := by
  simp [combineSet,Program.evalInst,execInstWithSvc,State.readReg,evalLogical,shiftVal,shift32,
    put32,BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_or]

theorem SetSpace.word_write (a : SetSpace c m p x y) {i : Nat} (hi : 4*i+4 ≤ bitmapBytes x y) :
    m.canWrite (setAddress p i) 4 = true :=
  Discv5.Action.ARM64.slice_write _ _ _ _ _ a.write hi

theorem SetSpace.word_read (a : SetSpace c m p x y) {i : Nat} (hi : 4*i+4 ≤ bitmapBytes x y) :
    m.canRead (setAddress p i) 4 = true := canRead_slice _ _ _ _ _ hi a.read

end Timer

end Discv5.ShellReceive.MacOS.ARM64
