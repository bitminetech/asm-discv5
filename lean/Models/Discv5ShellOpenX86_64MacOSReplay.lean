import Proofs.Discv5ShellOpenX86_64MacOSDecode
import Models.Discv5ShellOpenMacOS
import Models.Discv5ShellNowX86_64MacOS
import Models.Discv5ShellReceiveX86_64LinuxReplay
import Requirements.Discv5ShellSockaddrX86_64
import Requirements.Discv5ShellEndpointX86_64

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

open Discv5.ShellReceive.X86_64.Linux (fetch)

def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 offsets[i.val]!
def sockaddrBase (base : Val) : Val := base - 384
def endpointBase (base : Val) : Val := base - 240
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def localBase (s : Cpu) : Val := s.regs.rsp - 200
def scratch (s : Cpu) : Scratch := ⟨localBase s, localBase s + 128, localBase s + 132⟩

abbrev Completion := Discv5.ShellNow.X86_64.MacOS.Completion
structure Clobbers where
  api : Operation → Completion
  binder : Operation → Completion

/-- Process and thread state shared by all calls during the open. -/
class Host where
  tls : Val
  exportPC : Operation → Val
  resolver : Val
  unresolved : Operation → Bool

variable [host : Host]

def slide (base addr : Val) := base + (addr - linkBase .pinned)
def stub (base : Val) (op : Operation) := slide base (route .pinned op).stub
def helper (base : Val) (op : Operation) := slide base (route .pinned op).helper
def pointer (base : Val) (op : Operation) := slide base (route .pinned op).slot
def resolverCode (base : Val) := slide base (common .pinned)
def resolverSlot (base : Val) := slide base (binder .pinned)
def key (base : Val) := slide base (cookie .pinned)
def initialTarget (base : Val) (op : Operation) :=
  if host.unresolved op then helper base op else host.exportPC op

def arguments (s : Cpu) : Operation → Call
  | .errnoAddress => .errnoAddress
  | .socket => .socket (s.regs.rdi.truncate 32) (s.regs.rsi.truncate 32) (s.regs.rdx.truncate 32)
  | .setOption => .setOption (s.regs.rdi.truncate 32) (s.regs.rsi.truncate 32) (s.regs.rdx.truncate 32)
      s.regs.rcx (s.regs.r8.truncate 32) ((s.mem.readSize .d s.regs.rcx).truncate 32)
  | .bind => .bind (s.regs.rdi.truncate 32) s.regs.rsi (s.regs.rdx.truncate 32)
      ((List.range (s.regs.rdx.truncate 32).toNat).map fun i =>
        UInt8.ofBitVec (s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)))
  | .name => .name (s.regs.rdi.truncate 32) s.regs.rsi s.regs.rdx ((s.mem.readSize .d s.regs.rdx).truncate 32)
  | .close => .close (s.regs.rdi.truncate 32)

def applyWrites (m : Mem) (changes : List (Address × UInt8)) : Mem :=
  changes.foldl (fun mem pair => mem.write pair.1 pair.2.toBitVec) m

def result (c : Exchange) (flags : Clobbers) (op : Operation) : Val :=
  let value := returned c op
  if op = .errnoAddress then value else (flags.api op).value.extractLsb' 32 32 ++ value.truncate 32

def resume (c : Exchange) (flags : Clobbers) (op : Operation) (s : Cpu) : Cpu :=
  let after := {flags.api op with value := result c flags op}.finish s
  let m := applyWrites s.mem (writes c (arguments s op))
  {after with mem := m.writeSize .d host.tls ((errno c op).zeroExtend 64)}

def resolved (base : Val) (flags : Clobbers) (op : Operation) (s : Cpu) : Cpu :=
  let after := (flags.binder op).finish s
  {after with
    rip := host.exportPC op
    regs := {after.regs with
      rdi := s.regs.rdi, rsi := s.regs.rsi, rdx := s.regs.rdx,
      rcx := s.regs.rcx, r8 := s.regs.r8, r9 := s.regs.r9, rsp := s.regs.rsp + 16}
    mem := s.mem.writeSize .q (pointer base op) (host.exportPC op)}

inductive Observation
  | user (access : Access)
  | sockaddr (access : Access)
  | endpoint (access : Access)
  | loader (access : Access)
  | resolve (pc stack slot cookie : Val) (index : Nat)
  | native (pc stack tls : Val) (op : Operation) (call : Call)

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

def loaderAccess (s : Cpu) (instr : Instr) : Access :=
  match instr.op with
  | .jmp (.indirect (.mem ea)) => ⟨s.rip, instr.len, some (ea.addr s (s.rip + BitVec.ofNat 64 instr.len), 8), none⟩
  | _ => observe s instr

/-- Instruction forms in the Mach-O stubs, per-symbol helpers and shared
binder. Each step also decodes the fetched instruction and retires it. -/
inductive LoaderInstruction : Instr → Prop where
  | jump (d : Val) : LoaderInstruction ⟨.jmp (.indirect (.mem {ripRel := true, disp := d})),6⟩
  | index (x : Val) : LoaderInstruction ⟨.push .q (.imm x),5⟩
  | branch (d : Val) : LoaderInstruction ⟨.jmp (.rel d),5⟩
  | cookie (d : Val) : LoaderInstruction ⟨.lea .q .r11 {ripRel := true, disp := d},7⟩
  | push : LoaderInstruction ⟨.push .q (.reg .r11),2⟩

inductive LoaderRun (stop : Val) : List Nat → Cpu → List Observation → Cpu → Prop where
  | done (s) : LoaderRun stop [] s [] s
  | next {n} {s t u : Cpu} {trace} (ins : Instr) (form : LoaderInstruction ins)
      (live : s.ms = none) (running : s.rip ≠ stop)
      (decoded : decode (fetch s ins.len) = some ins)
      (retired : step ins s = t)
      (tail : LoaderRun stop n t trace u) :
      LoaderRun stop (ins.len :: n) s (.loader (loaderAccess s ins) :: trace) u

structure Attached (base sp : Val) (op : Operation) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = host.resolver
  stack : s.regs.rsp = sp - 224
  cookie : s.mem.readSize .q s.regs.rsp = key base
  index : s.mem.readSize .q (s.regs.rsp + 8) = BitVec.ofNat 64 (route .pinned op).index

inductive Dispatch (base stop sp : Val) (flags : Clobbers) (op : Operation) :
    Cpu → List Observation → Cpu → Prop where
  | bound {s t trace} (ready : host.unresolved op = false)
      (run : LoaderRun stop [6] s trace t) : Dispatch base stop sp flags op s trace t
  | lazy {s t trace} (pending : host.unresolved op = true)
      (run : LoaderRun stop [6,5,5,7,2,6] s trace t) (entry : Attached base sp op t) :
      Dispatch base stop sp flags op s (trace ++ [.resolve t.rip t.regs.rsp (pointer base op)
        (key base) (route .pinned op).index]) (resolved base flags op t)

inductive Replay (c : Exchange) (flags : Clobbers) (base stop originalSP : Val) :
    Cpu → List Observation → List Receipt → Cpu → Prop where
  | done (s : Cpu) : Replay c flags base stop originalSP s [] [] s
  | ordinary {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      (i : Slot) (instr : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (bytes : fetch s widths[i.val]! = bytesAt i)
      (decoded : decode (fetch s widths[i.val]!) = some instr)
      (retired : step instr s = t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (.user (observe s instr) :: trace) effects u
  | sockaddr {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = sockaddrBase base) (running : s.rip ≠ stop)
      (link : Discv5.ShellSockaddr.X86_64.continuation s = base + 221)
      (stack : s.regs.rsp = originalSP - 208)
      (completed : Discv5.ShellSockaddr.X86_64.Completed .macos (sockaddrBase base) (base + 221) s calls t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (calls.map .sockaddr ++ trace) effects u
  | endpoint {s t u : Cpu} {trace : List Observation} {effects : List Receipt}
      {calls : List Access}
      (pc : s.rip = endpointBase base) (running : s.rip ≠ stop)
      (link : Discv5.ShellEndpoint.X86_64.continuation s = base + 285)
      (stack : s.regs.rsp = originalSP - 208)
      (completed : Discv5.ShellEndpoint.X86_64.Completed .macos (endpointBase base) (base + 285) s calls t)
      (tail : Replay c flags base stop originalSP t trace effects u) :
      Replay c flags base stop originalSP s (calls.map .endpoint ++ trace) effects u
  | native {s t u : Cpu} {trace events effects}
      (op : Operation) (pc : s.rip = stub base op) (running : s.rip ≠ stop)
      (dispatch : Dispatch base stop originalSP flags op s events t)
      (live : t.ms = none) (target : t.rip = host.exportPC op) (stack : t.regs.rsp = originalSP - 208)
      (tail : Replay c flags base stop originalSP (resume c flags op t) trace effects u) :
      Replay c flags base stop originalSP s
        (events ++ .native t.rip t.regs.rsp host.tls op (arguments t op) :: trace)
        (observed c op (arguments t op) :: effects) u

def Finished (c : Exchange) (flags : Clobbers) (s t : Cpu)
    (trace : List Observation) (effects : List Receipt) : Prop :=
  Replay c flags s.rip (continuation s) s.regs.rsp s trace effects t ∧ t.rip = continuation s

end Discv5.ShellOpen.X86_64.MacOS
