import Proofs.Discv5ShellOpenX86_64WindowsDecode
import Models.Discv5ShellNowX86_64Windows
import Models.Discv5ShellReceiveX86_64LinuxReplay
import Requirements.Discv5ShellSockaddrX86_64
import Requirements.Discv5ShellEndpointX86_64

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.ShellReceive.X86_64.Linux (fetch)

def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 offsets[i.val]!
def sockaddrBase (base : Val) : Val := base - 416
def endpointBase (base : Val) : Val := base - 272
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def localBase (s : Cpu) : Val := s.regs.rsp - 648
def scratch (s : Cpu) : Scratch := ⟨localBase s + 48, localBase s + 176, localBase s + 180, localBase s + 184⟩

abbrev Completion := Discv5.ShellNow.X86_64.Windows.Completion
abbrev Clobbers := Operation → Completion

def api (s : Cpu) (op : Operation) : Val := s.mem.readSize .q (iatSlot s.rip op)

def arguments (s : Cpu) : Operation → Call
  | .startup => .startup (s.regs.rcx.truncate 16) s.regs.rdx
  | .socket => .socket (s.regs.rcx.truncate 32) (s.regs.rdx.truncate 32) (s.regs.r8.truncate 32)
  | .setOption => .setOption s.regs.rcx (s.regs.rdx.truncate 32) (s.regs.r8.truncate 32)
      s.regs.r9 ((s.mem.readSize .d (s.regs.rsp + 40)).truncate 32) ((s.mem.readSize .d s.regs.r9).truncate 32)
  | .ioctl => .ioctl s.regs.rcx (s.regs.rdx.truncate 32) s.regs.r8 ((s.mem.readSize .d s.regs.r8).truncate 32)
  | .bind => .bind s.regs.rcx s.regs.rdx (s.regs.r8.truncate 32)
      ((List.range (s.regs.r8.truncate 32).toNat).map fun i =>
        UInt8.ofBitVec (s.mem.read (s.regs.rdx + BitVec.ofNat 64 i)))
  | .name => .name s.regs.rcx s.regs.rdx s.regs.r8 ((s.mem.readSize .d s.regs.r8).truncate 32)
  | .lastError => .lastError
  | .close => .close s.regs.rcx
  | .cleanup => .cleanup

def applyWrites (m : Mem) (changes : List (Address × UInt8)) : Mem :=
  changes.foldl (fun mem pair => mem.write pair.1 pair.2.toBitVec) m

def result (c : Exchange) (flags : Clobbers) (op : Operation) (old : Option UInt32) : Val :=
  let value := returned c.replies old op
  if op = .socket then value else (flags op).rax.extractLsb' 32 32 ++ value.truncate 32

def resume (c : Exchange) (flags : Clobbers) (op : Operation) (old : Option UInt32) (s : Cpu) : Cpu :=
  let after := (flags op).finish s
  let m := applyWrites s.mem (writes c (arguments s op))
  { after with regs := {after.regs with rax := result c flags op old}, mem := (flags op).writeHome s.regs.rsp m }

inductive Observation
  | user (access : Access)
  | sockaddr (access : Access)
  | endpoint (access : Access)
  | thunk (pc slot : Val)
  | native (pc stack : Val) (op : Operation) (call : Call) (home : List Nat)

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

inductive Runs (c : Exchange) (flags : Clobbers) (owner : Cpu) :
    Cpu → List Observation → List Receipt → Cpu → Option UInt32 → Option UInt32 → Prop where
  | done (s : Cpu) {old} : Runs c flags owner s [] [] s old old
  | ordinary {s t u : Cpu} {old last : Option UInt32} {trace : List Observation} {effects : List Receipt}
      (i : Slot) (instr : Instr)
      (live : s.ms = none) (running : s.rip ≠ continuation owner) (pc : s.rip = pcAt owner.rip i)
      (bytes : fetch s widths[i.val]! = bytesAt i)
      (decoded : decode (fetch s widths[i.val]!) = some instr)
      (retired : step instr s = t)
      (tail : Runs c flags owner t trace effects u old last) :
      Runs c flags owner s (.user (observe s instr) :: trace) effects u old last
  | sockaddr {s t u : Cpu} {old last : Option UInt32} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = sockaddrBase owner.rip) (running : s.rip ≠ continuation owner)
      (link : Discv5.ShellSockaddr.X86_64.continuation s = owner.rip + 341)
      (stack : s.regs.rsp = owner.regs.rsp - 656)
      (completed : Discv5.ShellSockaddr.X86_64.Completed .windows (sockaddrBase owner.rip) (owner.rip + 341) s calls t)
      (tail : Runs c flags owner t trace effects u old last) :
      Runs c flags owner s (calls.map .sockaddr ++ trace) effects u old last
  | endpoint {s t u : Cpu} {old last : Option UInt32} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = endpointBase owner.rip) (running : s.rip ≠ continuation owner)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = owner.rip + 412)
      (stack : s.regs.rsp = owner.regs.rsp - 656)
      (completed : Discv5.ShellEndpoint.X86_64.Completed .windows (endpointBase owner.rip) (owner.rip + 412) s calls t)
      (tail : Runs c flags owner t trace effects u old last) :
      Runs c flags owner s (calls.map .endpoint ++ trace) effects u old last
  | thunk {s t u : Cpu} {trace effects old last} (op : Operation)
      (live : s.ms = none) (running : s.rip ≠ continuation owner)
      (pc : s.rip = stub op owner.rip) (bytes : fetch s 6 = stubBytes op)
      (decoded : decode (fetch s 6) = some (importInstruction (displacement op)))
      (retired : step (importInstruction (displacement op)) s = t)
      (tail : Runs c flags owner t trace effects u old last) :
      Runs c flags owner s (.thunk s.rip (iatSlot owner.rip op) :: trace) effects u old last
  | native {s u : Cpu} {trace effects old last} (op : Operation)
      (live : s.ms = none) (running : s.rip ≠ continuation owner)
      (pc : s.rip = api owner op) (stack : s.regs.rsp = owner.regs.rsp - 656)
      (licensed : op = .lastError ↔ old.isSome = true)
      (tail : Runs c flags owner (resume c flags op old s) trace effects u (pending c.replies op) last) :
      Runs c flags owner s (.native s.rip s.regs.rsp op (arguments s op)
        ((flags op).homeWrites.map (fun x => x.1.val)) :: trace)
        (observed c old op (arguments s op) :: effects) u old last

abbrev Replay (c : Exchange) (flags : Clobbers) (owner s : Cpu)
    (trace : List Observation) (effects : List Receipt) (t : Cpu)
    (old : Option UInt32 := none) (last : Option UInt32 := none) : Prop :=
  Runs c flags owner s trace effects t old last

def Finished (c : Exchange) (flags : Clobbers) (s t : Cpu)
    (trace : List Observation) (effects : List Receipt) : Prop :=
  (∃ last, Runs c flags s s trace effects t none last) ∧ t.rip = continuation s

end Discv5.ShellOpen.X86_64.Windows
