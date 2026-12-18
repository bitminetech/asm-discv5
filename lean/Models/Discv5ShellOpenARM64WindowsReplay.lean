import Proofs.Discv5ShellOpenARM64WindowsDecode

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

def continuation (s : State) : Address := s.readReg64 .lr
def userProgram (base : Address) : Program := program base id
def code (s : State) : Region := ⟨s.pc, 456⟩
def sockaddrCode (s : State) : Region := ⟨sockaddrBase s.pc, 148⟩
def endpointCode (s : State) : Region := ⟨endpointBase s.pc, 136⟩
def localBase (s : State) : Address := s.sp - 624
def frame (s : State) : Region := ⟨localBase s, 624⟩
def input (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def context (s : State) : Region := ⟨s.readReg64 .x1, 64⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 56⟩
def scratch (s : State) : Scratch := ⟨localBase s, localBase s + 128, localBase s + 132, localBase s + 136⟩

def stubRegion (s : State) (op : Operation) : Region := ⟨stub op s.pc, 12⟩
def iatRegion (s : State) (op : Operation) : Region := ⟨iatSlot op s.pc, 8⟩
def api (owner : State) (op : Operation) : Address := owner.mem.read64 (iatSlot op owner.pc)

def executableRegions (s : State) : List Region := [code s, sockaddrCode s, endpointCode s] ++ imports.map (stubRegion s)
def readableRegions (s : State) : List Region := [frame s, context s, input s] ++ imports.map (iatRegion s)
def writableRegions (s : State) : List Region := [frame s, context s, eventStorage s]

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

structure Environment extends Exchange where
  volatile : Operation → Discv5.ShellNow.ARM64.System.Completion

def arguments (s : State) : Operation → Call
  | .startup => .startup ((s.readReg64 .x0).truncate 16) (s.readReg64 .x1)
  | .socket => .socket ((s.readReg64 .x0).truncate 32) ((s.readReg64 .x1).truncate 32)
      ((s.readReg64 .x2).truncate 32)
  | .setOption => .setOption (s.readReg64 .x0) ((s.readReg64 .x1).truncate 32)
      ((s.readReg64 .x2).truncate 32) (s.readReg64 (.gpr 3)) ((s.readReg64 (.gpr 4)).truncate 32)
      (s.mem.read32 (s.readReg64 (.gpr 3)))
  | .ioctl => .ioctl (s.readReg64 .x0) ((s.readReg64 .x1).truncate 32) (s.readReg64 .x2)
      (s.mem.read32 (s.readReg64 .x2))
  | .bind => .bind (s.readReg64 .x0) (s.readReg64 .x1) ((s.readReg64 .x2).truncate 32)
      ((List.range ((s.readReg64 .x2).truncate 32).toNat).map fun i =>
        UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i)))
  | .name => .name (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
      (s.mem.read32 (s.readReg64 .x2))
  | .lastError => .lastError
  | .close => .close (s.readReg64 .x0)
  | .cleanup => .cleanup

def NativeLoan (owner s : State) : Operation → Prop
  | .startup => WriteLoan owner s (s.readReg64 .x1) 408
  | .setOption => ReadLoan owner s (s.readReg64 (.gpr 3)) 4
  | .ioctl => ReadLoan owner s (s.readReg64 .x2) 4 ∧ WriteLoan owner s (s.readReg64 .x2) 4
  | .bind => ReadLoan owner s (s.readReg64 .x1) ((s.readReg64 .x2).truncate 32).toNat
  | .name => WriteLoan owner s (s.readReg64 .x1) 128 ∧ ReadLoan owner s (s.readReg64 .x2) 4 ∧
      WriteLoan owner s (s.readReg64 .x2) 4
  | _ => True

def applyWrites (m : Memory) (edits : List (Address × UInt8)) : Memory :=
  edits.foldl (fun mem pair => mem.write8 pair.1 pair.2.toBitVec) m

def resultReg (c : Environment) (op : Operation) (old : Option UInt32) : Address :=
  let result := returned c.replies old op
  if op = .socket then result
  else ((c.volatile op).scratch 0).extractLsb' 32 32 ++ result.truncate 32

def resume (c : Environment) (op : Operation) (old : Option UInt32) (s : State) : State :=
  let m := applyWrites s.mem (writes c.toExchange (arguments s op))
  let regs := { c.volatile op with value := resultReg c op old }
  (regs.state s).setMem m

def linkSlot : Operation → Slot
  | .startup => 30
  | .socket => 47
  | .setOption => 60
  | .ioctl => 68
  | .bind => 77
  | .name => 84
  | .lastError => 91
  | .close => 94
  | .cleanup => 102

def Linked (owner s : State) (op : Operation) : Prop :=
  continuation s = pcAt owner.pc (linkSlot op) ∨
    (op = .lastError ∧ continuation s = pcAt owner.pc 100)

inductive Observation
  | user (access : Discv5.ShellSockaddr.ARM64.Observation)
  | sockaddr (access : Discv5.ShellSockaddr.ARM64.Observation)
  | endpoint (access : Discv5.ShellSockaddr.ARM64.Observation)
  | native (pc : Address) (call : Call)
  deriving DecidableEq

def observe (_ : Slot) (instr : Instr) (s : State) : Observation :=
  .user (Discv5.ShellSockaddr.ARM64.observe instr s)

def Fetches (base : Address) (s : State) (i : Slot) (instr : Instr) : Prop :=
  s.status = .Running ∧ s.pc = pcAt base i ∧ decoded i = some instr ∧
    (userProgram base).fetchMem s.mem s.pc = some instr

def StubFetch (base : Address) (s : State) (op : Operation) (i : Fin 3) : Prop :=
  s.status = .Running ∧ s.pc = stubPC base op i ∧
    (userProgram base).fetchMem s.mem s.pc = some (stubInstruction op i)

def stubObserve (op : Operation) (i : Fin 3) (s : State) : Observation :=
  .user (Discv5.ShellSockaddr.ARM64.observe (stubInstruction op i) s)

inductive Replay (owner : State) (c : Environment) :
    State → List Observation → List Receipt → State → Option UInt32 → Option UInt32 → Prop where
  | done (s) {old} : Replay owner c s [] [] s old old
  | ordinary {s t final : State} {trace effects} {old last : Option UInt32}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Replay owner c t trace effects final old last) :
      Replay owner c s (observe i instr s :: trace) effects final old last
  | stub {s t final : State} {trace effects} {old last : Option UInt32} (op : Operation) (i : Fin 3)
      (instr : StubFetch owner.pc s op i) (live : s.pc ≠ continuation owner)
      (loan : UserLoan owner s (stubInstruction op i))
      (step : (userProgram owner.pc).evalInst (stubInstruction op i) s = t)
      (tail : Replay owner c t trace effects final old last) :
      Replay owner c s (stubObserve op i s :: trace) effects final old last
  | native {s final : State} {trace effects} {old last : Option UInt32} (op : Operation)
      (running : s.status = .Running) (whereAt : s.pc = api owner op) (live : s.pc ≠ continuation owner)
      (link : Linked owner s op) (stack : s.sp = localBase owner)
      (loan : NativeLoan owner s op) (licensed : op = .lastError ↔ old.isSome = true)
      (tail : Replay owner c (resume c op old s) trace effects final (pending c.replies op) last) :
      Replay owner c s (.native s.pc (arguments s op) :: trace)
        (observed c.toExchange old op (arguments s op) :: effects) final old last
  | sockaddr {s t final : State} {trace events effects} {old last : Option UInt32}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 73) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .windows s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (child : Discv5.ShellSockaddr.ARM64.Completed .windows s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final old last) :
      Replay owner c s (events.map .sockaddr ++ trace) effects final old last
  | endpoint {s t final : State} {trace events effects} {old last : Option UInt32}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 88) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .windows s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (child : Discv5.ShellEndpoint.ARM64.Completed .windows s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final old last) :
      Replay owner c s (events.map .endpoint ++ trace) effects final old last

def Finished (s : State) (c : Environment) (t : State) (trace : List Observation)
    (effects : List Receipt) : Prop :=
  (∃ last, Replay s c s trace effects t none last) ∧ t.pc = continuation s

theorem Replay.append {owner c s t final trace more effects later old middle last}
    (first : Replay owner c s trace effects t old middle)
    (second : Replay owner c t more later final middle last) :
    Replay owner c s (trace ++ more) (effects ++ later) final old last := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan step (ih second)
  | stub op i fetch live loan step tail ih =>
    exact .stub op i fetch live loan step (ih second)
  | native op running pc live link stack loan licensed tail ih =>
    exact .native op running pc live link stack loan licensed (ih second)
  | sockaddr start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.sockaddr start live link stack checked source target child (ih second)
  | endpoint start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.endpoint start live link stack checked source target child (ih second)

end Discv5.ShellOpen.ARM64.Windows
