import Proofs.Discv5ShellOpenX86_64LinuxDecode
import Models.Discv5ShellOpenLinux
import Models.Discv5ShellReceiveX86_64LinuxReplay
import Requirements.Discv5ShellSockaddrX86_64
import Requirements.Discv5ShellEndpointX86_64

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

open Discv5.ShellReceive.X86_64.Linux (fetch returnFromTrap Native)

def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 offsets[i.val]!
def sockaddrBase (base : Val) : Val := base - 416
def endpointBase (base : Val) : Val := base - 272
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def localBase (s : Cpu) : Val := s.regs.rsp - 200
def scratch (s : Cpu) : Scratch := ⟨localBase s, localBase s + 128, localBase s + 132⟩

def trapOffset : Operation → Nat
  | .socket => 137
  | .setOption => 204
  | .bind => 243
  | .name => 283
  | .close => 326

def arguments (s : Cpu) : Operation → Call
  | .socket => .socket s.regs.rax s.regs.rdi s.regs.rsi s.regs.rdx
  | .setOption => .setOption s.regs.rax s.regs.rdi s.regs.rsi s.regs.rdx s.regs.r10 s.regs.r8
      ((s.mem.readSize .d s.regs.r10).truncate 32)
  | .bind => .bind s.regs.rax s.regs.rdi s.regs.rsi s.regs.rdx
      ((List.range s.regs.rdx.toNat).map fun i => UInt8.ofBitVec (s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)))
  | .name => .name s.regs.rax s.regs.rdi s.regs.rsi s.regs.rdx ((s.mem.readSize .d s.regs.rdx).truncate 32)
  | .close => .close s.regs.rax s.regs.rdi

def applyWrites (m : Mem) (addr len : Address) (writes : Discv5.ShellOpen.Linux.Writes) : Mem :=
  (writes.patch ⟨addr, len, 0⟩).foldl (fun mem pair => mem.write pair.1 pair.2.toBitVec) m

def resume (c : Exchange) (flags : Operation → Val) (op : Operation) (s : Cpu) : Cpu :=
  returnFromTrap s (returned c.replies op) (flags op)
    (applyWrites s.mem s.regs.rsi s.regs.rdx (changes c op))

def observed (c : Exchange) (s : Cpu) (op : Operation) : Receipt :=
  ⟨arguments s op, returned c.replies op, changes c op⟩

inductive Observation
  | user (access : Access)
  | sockaddr (access : Access)
  | endpoint (access : Access)
  | trap (pc : Val) (call : Call)

def observe (s : Cpu) (instr : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 instr.len
  match instr.op with
  | .bin .cmp size (.mem ea) _ | .mov size (.reg _) (.mem ea) =>
    ⟨s.rip, instr.len, some (ea.addr s next, size.bytes), none⟩
  | .mov size (.mem ea) _ =>
    ⟨s.rip, instr.len, none, some (ea.addr s next, size.bytes)⟩
  | .push .. | .call .. =>
    ⟨s.rip, instr.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop .. | .ret =>
    ⟨s.rip, instr.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instr.len, none, none⟩

/-- The syscall returns through RCX and clobbers R11 with a native flags word.
Each operation occurs at most once. No condition on these flags words is needed. -/
inductive Replay (c : Exchange) (flags : Operation → Val) (base stop originalSP : Val) :
    Cpu → List Observation → List Receipt → Cpu → Prop where
  | done (s : Cpu) : Replay c flags base stop originalSP s [] [] s
  | ordinary {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      (i : Slot) (instr : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (bytes : fetch s widths[i.val]! = bytesAt i)
      (decoded : decode (fetch s widths[i.val]!) = some (.user instr))
      (retired : step instr s = t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (.user (observe s instr) :: trace) effects u
  | sockaddr {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = sockaddrBase base) (running : s.rip ≠ stop)
      (link : Discv5.ShellSockaddr.X86_64.continuation s = base + 229)
      (stack : s.regs.rsp = originalSP - 208)
      (completed : Discv5.ShellSockaddr.X86_64.Completed .linux (sockaddrBase base) (base + 229) s calls t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (calls.map .sockaddr ++ trace) effects u
  | endpoint {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = endpointBase base) (running : s.rip ≠ stop)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = base + 306)
      (stack : s.regs.rsp = originalSP - 208)
      (completed : Discv5.ShellEndpoint.X86_64.Completed .linux (endpointBase base) (base + 306) s calls t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (calls.map .endpoint ++ trace) effects u
  | trap {s u : Cpu} {trace : List Observation} {effects : List Receipt}
      (op : Operation) (live : s.ms = none) (running : s.rip ≠ stop)
      (pc : s.rip = base + BitVec.ofNat 64 (trapOffset op)) (bytes : fetch s 2 = [0x0f, 0x05])
      (tail : Replay c flags base stop originalSP (resume c flags op s) trace effects u) :
      Replay c flags base stop originalSP s (.trap s.rip (arguments s op) :: trace) (observed c s op :: effects) u

def Finished (c : Exchange) (flags : Operation → Val) (s t : Cpu)
    (trace : List Observation) (effects : List Receipt) : Prop :=
  Replay c flags s.rip (continuation s) s.regs.rsp s trace effects t ∧ t.rip = continuation s

end Discv5.ShellOpen.X86_64.Linux
