import Proofs.Discv5ShellOpenARM64LinuxDecode
import Models.Discv5ShellOpenLinux

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

def continuation (s : State) : Address := s.readReg64 .lr
def userProgram (base : Address) : Program := program base id
def code (s : State) : Region := ⟨s.pc, 352⟩
def sockaddrCode (s : State) : Region := ⟨sockaddrBase s.pc, 148⟩
def endpointCode (s : State) : Region := ⟨endpointBase s.pc, 136⟩
def localBase (s : State) : Address := s.sp - 208
def frame (s : State) : Region := ⟨localBase s, 208⟩
def input (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def context (s : State) : Region := ⟨s.readReg64 .x1, 64⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 56⟩
def scratch (s : State) : Scratch := ⟨localBase s + 64, localBase s + 192, localBase s + 196⟩

def executableRegions (s : State) : List Region := [code s, sockaddrCode s, endpointCode s]
def readableRegions (s : State) : List Region := [frame s, context s, input s]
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

def trapSlot : Operation → Slot
  | .socket => 30
  | .setOption => 44
  | .bind => 55
  | .name => 64
  | .close => 75

def arguments (s : State) : Operation → Call
  | .socket => .socket (s.readReg64 (.gpr 8)) (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
  | .setOption => .setOption (s.readReg64 (.gpr 8)) (s.readReg64 .x0) (s.readReg64 .x1)
      (s.readReg64 .x2) (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 4)) (s.mem.read32 (s.readReg64 (.gpr 3)))
  | .bind => .bind (s.readReg64 (.gpr 8)) (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
      ((List.range (s.readReg64 .x2).toNat).map fun i =>
        UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i)))
  | .name => .name (s.readReg64 (.gpr 8)) (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
      (s.mem.read32 (s.readReg64 .x2))
  | .close => .close (s.readReg64 (.gpr 8)) (s.readReg64 .x0)

def TrapLoan (owner s : State) : Operation → Prop
  | .socket | .close => True
  | .setOption => ReadLoan owner s (s.readReg64 (.gpr 3)) 4
  | .bind => ReadLoan owner s (s.readReg64 .x1) (s.readReg64 .x2).toNat
  | .name => WriteLoan owner s (s.readReg64 .x1) 128 ∧
      ReadLoan owner s (s.readReg64 .x2) 4 ∧ WriteLoan owner s (s.readReg64 .x2) 4

def applyWrites (m : Memory) (addr len : Address) (writes : Writes) : Memory :=
  (writes.patch ⟨addr, len, 0⟩).foldl (fun mem pair => mem.write8 pair.1 pair.2.toBitVec) m

def resume (c : Exchange) (op : Operation) (s : State) : State :=
  let m := applyWrites s.mem (s.readReg64 .x1) (s.readReg64 .x2) (changes c op)
  ((s.setMem m).writeReg64 .x0 (returned c.replies op)).advancePC

def observed (c : Exchange) (s : State) (op : Operation) : Receipt :=
  ⟨arguments s op, returned c.replies op, changes c op⟩

inductive Observation
  | user (access : Discv5.ShellSockaddr.ARM64.Observation)
  | sockaddr (access : Discv5.ShellSockaddr.ARM64.Observation)
  | endpoint (access : Discv5.ShellSockaddr.ARM64.Observation)
  | trap (pc : Address) (call : Call)
  deriving DecidableEq

def observe (_ : Slot) (instr : Instr) (s : State) : Observation :=
  .user (Discv5.ShellSockaddr.ARM64.observe instr s)

def Fetches (base : Address) (s : State) (i : Slot) (instr : Instr) : Prop :=
  s.status = .Running ∧ s.pc = pcAt base i ∧ decoded i = some instr ∧
    (userProgram base).fetchMem s.mem s.pc = some instr

inductive Replay (owner : State) (c : Exchange) :
    State → List Observation → List Receipt → State → Prop where
  | done (s) : Replay owner c s [] [] s
  | ordinary {s t final : State} {trace effects}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (observe i instr s :: trace) effects final
  | trap {s final : State} {trace effects} (op : Operation)
      (inCode : Fetches owner.pc s (trapSlot op) (.system false 0)) (live : s.pc ≠ continuation owner)
      (loan : TrapLoan owner s op)
      (tail : Replay owner c (resume c op s) trace effects final) :
      Replay owner c s (.trap s.pc (arguments s op) :: trace) (observed c s op :: effects) final
  | sockaddr {s t final : State} {trace events effects}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 51) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .linux s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (child : Discv5.ShellSockaddr.ARM64.Completed .linux s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (events.map .sockaddr ++ trace) effects final
  | endpoint {s t final : State} {trace events effects}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 70) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (child : Discv5.ShellEndpoint.ARM64.Completed .linux s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (events.map .endpoint ++ trace) effects final

def Finished (s : State) (c : Exchange) (t : State) (trace : List Observation)
    (effects : List Receipt) : Prop := Replay s c s trace effects t ∧ t.pc = continuation s

theorem Replay.append {owner c s t final trace more effects later}
    (first : Replay owner c s trace effects t)
    (second : Replay owner c t more later final) :
    Replay owner c s (trace ++ more) (effects ++ later) final := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan step (ih second)
  | trap op fetched live loan tail ih => exact .trap op fetched live loan (ih second)
  | sockaddr start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.sockaddr start live link stack checked source target child (ih second)
  | endpoint start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.endpoint start live link stack checked source target child (ih second)

end Discv5.ShellOpen.ARM64.Linux
