import Models.Discv5ShellNowX86_64MacOS
import Requirements.Discv5ZeroX86_64

import Reference.Discv5ShellSend

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)

abbrev Volatile := Discv5.ShellNow.X86_64.MacOS.Completion

structure SendArguments where
  descriptor : BitVec 32
  payload : Val
  size : Val
  flags : BitVec 32
  destination : Val
  destinationSize : BitVec 32
  deriving DecidableEq

def arguments (s : Cpu) : SendArguments :=
  ⟨s.regs.rdi.truncate 32, s.regs.rsi, s.regs.rdx, s.regs.rcx.truncate 32,
    s.regs.r8, s.regs.r9.truncate 32⟩

def replyRegister : Completion → Val
  | .accepted n => BitVec.ofNat 64 n
  | .rejected _ => -1

def SendArguments.Permitted (g : Grants) (call : SendArguments) : Prop :=
  call.flags = 0 ∧
  (∀ i < call.size.toNat, g.readable (call.payload + BitVec.ofNat 64 i) ∧
    canonical (call.payload + BitVec.ofNat 64 i) = true) ∧
  (∀ i < call.destinationSize.toNat, g.readable (call.destination + BitVec.ofNat 64 i) ∧
    canonical (call.destination + BitVec.ofNat 64 i) = true)

def readBytes (m : Mem) (p : Val) (length : Nat) : List UInt8 :=
  (List.range length).map fun i => UInt8.ofBitVec (m.read (p + BitVec.ofNat 64 i))

def asRequest (s : Cpu) (socket : Socket) : Request :=
  let arg := arguments s
  ⟨UInt64.ofBitVec (arg.descriptor.zeroExtend 64), socket.identity,
    readBytes s.mem arg.destination arg.destinationSize.toNat,
    readBytes s.mem arg.payload arg.size.toNat⟩

inductive Cancellation where
  | beforeSyscall
  | interruptedSyscall
  deriving DecidableEq

inductive NativeOutcome where
  | returns (completion : Completion)
  | handsOff (reason : Cancellation)
  deriving DecidableEq

structure APIs where
  sendto : Val
  errno : Val
  threadErrno : Val
  legacyErrno : Val
  sendVolatile : Volatile
  errnoVolatile : Volatile
  cancellationEnabled : Bool

def APIs.sendReturn (api : APIs) (c : Completion) (s : Cpu) : Cpu :=
  let result := {api.sendVolatile with value := replyRegister c}.finish s
  match c with
  | .accepted _ => result
  | .rejected error => {result with
      mem := (result.mem.writeSize .d api.legacyErrno (error.toBitVec.zeroExtend 64)).writeSize
        .d api.threadErrno (error.toBitVec.zeroExtend 64)}

def APIs.errnoReturn (api : APIs) (s : Cpu) : Cpu :=
  {api.errnoVolatile with value := api.threadErrno}.finish s

def ReturnSlotPermitted (g : Grants) (s : Cpu) : Prop :=
  (∀ i < 8, g.readable (s.regs.rsp + BitVec.ofNat 64 i) ∧
    canonical (s.regs.rsp + BitVec.ofNat 64 i) = true) ∧
  canonical (s.regs.rsp + 8) = true ∧
  g.executable (s.mem.readSize .q s.regs.rsp) ∧
  canonical (s.mem.readSize .q s.regs.rsp) = true

def ErrnoWritePermitted (api : APIs) (g : Grants) : Completion → Prop
  | .accepted _ => True
  | .rejected _ => ∀ a ∈ [api.threadErrno, api.legacyErrno], ∀ i < 4,
      g.writable (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true

/-- The projected native step reads the incoming return slot, applies the
Darwin/System V register boundary, and records the one send result or the
terminal runtime handoff. The API's own stack and opaque internal state do
not belong to the wrapper's caller-owned projection. -/
inductive SendTransition (api : APIs) (g : Grants)
    (table : DescriptorTable) (socket : Socket) (before : Cpu) :
    NativeOutcome → Option Cpu → Prop where
  | returns (completion : Completion) :
      before.rip = api.sendto → before.ms = none →
      (arguments before).Permitted g → ReturnSlotPermitted g before →
      ErrnoWritePermitted api g completion →
      Owns table socket → (asRequest before socket).descriptor = socket.descriptor →
      completion.Valid .macos (asRequest before socket) →
      SendTransition api g table socket before (.returns completion)
        (some (api.sendReturn completion before))
  | cancelled (reason : Cancellation) :
      api.cancellationEnabled = true →
      before.rip = api.sendto → before.ms = none →
      (arguments before).Permitted g →
      Owns table socket → (asRequest before socket).descriptor = socket.descriptor →
      SendTransition api g table socket before (.handsOff reason) none

/-- The wrapper may read errno only for the outstanding failed send. The
thread-local value must still be the one written by that send. -/
inductive ErrnoTransition (api : APIs) (g : Grants) (error : UInt32) (before : Cpu) : Cpu → Prop where
  | returns :
      before.rip = api.errno → before.ms = none → ReturnSlotPermitted g before →
      before.mem.readSize .d api.threadErrno = error.toBitVec.zeroExtend 64 →
      ErrnoTransition api g error before (api.errnoReturn before)

end Discv5.ShellSend.X86_64.MacOS
