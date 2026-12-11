import Models.Discv5ShellReceiveARM64Linux
import Requirements.Discv5ShellEndpointARM64

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)
open Discv5.ShellEndpoint.ARM64 (Completed Segment)

def userProgram (base : Address) : Program := program base id

def code (s : State) : Region := ⟨s.pc, 352⟩
def clockCode (s : State) : Region := ⟨clockBase s.pc, 68⟩
def endpointCode (s : State) : Region := ⟨endpointBase s.pc, 136⟩
def frame (s : State) : Region := ⟨s.sp - 240, 240⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def deadlineWord (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, eventCapacity⟩

def executableRegions (s : State) : List Region := [code s, clockCode s, endpointCode s]
def readableRegions (s : State) : List Region := [frame s, context s, deadlineWord s]
def writableRegions (s : State) : List Region := [frame s, eventStorage s]

def Writable (s : State) (addr : Address) : Prop :=
  ∃ r ∈ writableRegions s, r.Contains addr

def InLoan (regions : List Region) (addr : Address) (size : Nat) : Prop :=
  ∀ j < size, ∃ r ∈ regions, r.Contains (addr + BitVec.ofNat 64 j)

def ReadLoan (owner s : State) (addr : Address) (size : Nat) : Prop :=
  InLoan (readableRegions owner) addr size ∧ s.mem.canRead addr size = true

def WriteLoan (owner s : State) (addr : Address) (size : Nat) : Prop :=
  InLoan (writableRegions owner) addr size ∧ s.mem.canWrite addr size = true

def UserLoan (owner s : State) (instr : Instr) : Prop :=
  match instr with
  | .ldr _ width _ _ mode => ReadLoan owner s (evalAddrMode s mode).1 width.bytes
  | .str width _ mode => WriteLoan owner s (evalAddrMode s mode).1 width.bytes
  | .ldp width _ _ _ mode => ReadLoan owner s (evalAddrMode s mode).1 (width.bits / 4)
  | .stp width _ _ mode => WriteLoan owner s (evalAddrMode s mode).1 (width.bits / 4)
  | _ => True

def PollLoan (owner s : State) : Prop :=
  ReadLoan owner s (s.readReg64 .x0) 6 ∧ WriteLoan owner s (s.readReg64 .x0 + 6) 2 ∧
  (s.readReg64 .x2 ≠ 0 → ReadLoan owner s (s.readReg64 .x2) 16 ∧ WriteLoan owner s (s.readReg64 .x2) 16)

def ReceiveLoan (owner s : State) : Prop :=
  WriteLoan owner s (s.readReg64 .x1) packetCapacity ∧
  WriteLoan owner s (s.readReg64 (.gpr 4)) senderCapacity ∧
  ReadLoan owner s (s.readReg64 (.gpr 5)) 4 ∧ WriteLoan owner s (s.readReg64 (.gpr 5)) 4 ∧
  s.readReg64 .x1 = (eventStorage owner).base + 56

inductive Observation
  | user (access : Discv5.ShellSockaddr.ARM64.Observation) (divideOperands : Option (Address × Address))
  | clock (access : Discv5.ShellNow.ARM64.Linux.Observation)
  | endpoint (access : Discv5.ShellSockaddr.ARM64.Observation)
  | poll (pc : Address) (call : PollCall)
  | receive (pc : Address) (call : ReceiveCall)

/-- A divider may have an operand-dependent cost. Its two input registers
come from the public clock and deadline. Memory values stay out of the trace. -/
def observe (i : Slot) (instr : Instr) (s : State) : Observation :=
  .user (Discv5.ShellSockaddr.ARM64.observe instr s)
    (if i.val = 14 then some (s.readReg64 (.gpr 9), s.readReg64 (.gpr 10)) else none)

inductive Effect
  | clock (completion : Completion)
  | poll (call : PollCall) (completion : PollCompletion)
  | receive (call : ReceiveCall) (completion : ReceiveCompletion)

def Fetches (base : Address) (s : State) (i : Slot) (instr : Instr) : Prop :=
  s.status = .Running ∧ s.pc = pcAt base i ∧ decoded i = some instr ∧
    (userProgram base).fetchMem s.mem s.pc = some instr

/-- The registered helpers execute at their linked entry addresses after
the actual BL. Both SVC sites use the decoded instruction and the registers
that the preceding AArch64 instructions established. -/
inductive Replay (owner : State) :
    State → List Observation → List Effect → State → Prop where
  | done (s : State) : Replay owner s [] [] s
  | ordinary {s t final : State} {trace effects}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Replay owner t trace effects final) :
      Replay owner s (observe i instr s :: trace) effects final
  | clock {s t final : State} {trace clockTrace effects}
      (completion : Completion)
      (whereAt : s.pc = clockBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : clockLink owner.pc (continuation s)) (stack : s.sp = owner.sp - 224)
      (checked : Discv5.ShellNow.ARM64.Linux.Entry s)
      (child : Discv5.ShellNow.ARM64.Linux.Returned s.pc (continuation s) completion s clockTrace t)
      (tail : Replay owner t trace effects final) :
      Replay owner s (clockTrace.map .clock ++ trace) (.clock completion :: effects) final
  | endpoint {s t final : State} {trace endpointTrace effects}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = endpointLink owner.pc) (stack : s.sp = owner.sp - 224)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (child : Completed .linux (endpointBase owner.pc) (endpointLink owner.pc) s endpointTrace t)
      (tail : Replay owner t trace effects final) :
      Replay owner s (endpointTrace.map .endpoint ++ trace) effects final
  | poll {s final : State} {trace effects} (completion : PollCompletion)
      (inCode : Fetches owner.pc s pollSlot (.system false 0)) (live : s.pc ≠ continuation owner)
      (number : s.readReg64 (.gpr 8) = 73) (loan : PollLoan owner s)
      (tail : Replay owner
        (returnFromTrap s completion.result (completion.memory s)) trace effects final) :
      Replay owner s (.poll s.pc (pollCall s) :: trace) (.poll (pollCall s) completion :: effects) final
  | receive {s final : State} {trace effects} (completion : ReceiveCompletion)
      (inCode : Fetches owner.pc s receiveSlot (.system false 0)) (live : s.pc ≠ continuation owner)
      (number : s.readReg64 (.gpr 8) = 207) (loan : ReceiveLoan owner s)
      (tail : Replay owner
        (returnFromTrap s completion.result (completion.memory s)) trace effects final) :
      Replay owner s (.receive s.pc (receiveCall s) :: trace)
        (.receive (receiveCall s) completion :: effects) final

def Finished (s t : State) (observations : List Observation) (effects : List Effect) : Prop :=
  Replay s s observations effects t ∧ t.pc = continuation s

theorem Replay.append {owner s t final trace more effects later}
    (first : Replay owner s trace effects t)
    (second : Replay owner t more later final) :
    Replay owner s (trace ++ more) (effects ++ later) final := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan step (ih second)
  | clock c start live link stack checked child tail ih =>
    simpa only [List.append_assoc, List.cons_append] using Replay.clock c start live link stack checked child (ih second)
  | endpoint start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.endpoint start live link stack checked source target child (ih second)
  | poll c fetched live number loan tail ih =>
    exact .poll c fetched live number loan (ih second)
  | receive c fetched live number loan tail ih =>
    exact .receive c fetched live number loan (ih second)

end Discv5.ShellReceive.ARM64.Linux
