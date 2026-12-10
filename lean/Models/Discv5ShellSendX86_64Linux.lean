import Models.Discv5ShellSendX86_64Decode
import Requirements.Discv5ShellSockaddrX86_64Linux
import Reference.Discv5ShellSend

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

abbrev Site := Slot .linux

def text (base : Val) : Region := ⟨base, linuxImage.length⟩
def childBase (base : Val) : Val := base - BitVec.ofNat 64 linuxArchiveOffset
def childText (base : Val) : Region := ⟨childBase base, Discv5.ShellSockaddr.X86_64.Profile.linuxImage.length⟩
def frame (sp : Val) : Region := ⟨sp - 192, 192⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def actionRegion (s : Cpu) : Action → Region
  | .other _ => ⟨s.regs.rsi, 16⟩
  | .send _ payload => ⟨s.regs.rsi, 56 + payload.length⟩
def eventRegion (s : Cpu) : Region := ⟨s.regs.rdx, 24⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def sockaddrAddress (s : Cpu) : Val := s.regs.rsp - 184
def pcAt (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 linuxOffsets[i.val]!
def trapSite : Site := ⟨30, by decide⟩

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map fun j => UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat

def readBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (m.read (a + BitVec.ofNat 64 i))

def encodeSocket (s : Cpu) (socket : Socket) : Prop :=
  s.mem.readSize .q s.regs.rdi = socket.descriptor.toBitVec ∧
  s.mem.readSize .q (s.regs.rdi + 8) = socket.family.toBitVec

def encodeAction (s : Cpu) : Action → Prop
  | .other kind => s.mem.readSize .q (s.regs.rsi + 8) = kind.toBitVec
  | .send endpoint payload =>
    let view := {s with regs := {s.regs with rdi := s.regs.rsi + 16}}
    s.mem.readSize .q (s.regs.rsi + 8) = 1 ∧ Discv5.ShellSockaddr.X86_64.Encoded view endpoint ∧
    s.mem.readSize .q (s.regs.rsi + 48) = BitVec.ofNat 64 payload.length ∧
    readBytes s.mem (s.regs.rsi + 56) payload.length = payload

def encodeEvent (initial finished : Cpu) (event : SentEvent) : Prop :=
  finished.mem.readSize .q initial.regs.rdx = event.size.toBitVec ∧
  finished.mem.readSize .q (initial.regs.rdx + 8) = event.kind.toBitVec ∧
  finished.mem.readSize .q (initial.regs.rdx + 16) = event.error.toBitVec

def reads (s : Cpu) (action : Action) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (returnSlot s.regs.rsp).Contains a ∨
  (context s).Contains a ∨ (actionRegion s action).Contains a

def writes (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (eventRegion s).Contains a

/-- All extents come from the trusted caller. The action's discriminant and
packet length do not establish accessible storage. The context stays live
through the synchronous completion, and other descriptors can be used by peers. -/
structure Entry (g : Grants) (table : DescriptorTable) (socket : Socket) (action : Action)
    (s : Cpu) : Prop where
  loaded : ∀ i < linuxImage.length,
    s.mem.read (s.rip + BitVec.ofNat 64 i) = linuxImage[i]!.toBitVec
  childLoaded : ∀ i < Discv5.ShellSockaddr.X86_64.Profile.linuxImage.length,
    s.mem.read (childBase s.rip + BitVec.ofNat 64 i) = Discv5.ShellSockaddr.X86_64.Profile.linuxImage[i]!.toBitVec
  live : s.ms = none
  codeRoom : linuxArchiveOffset ≤ s.rip.toNat
  codeValid : (text s.rip).Valid
  childCodeValid : (childText s.rip).Valid
  stackRoom : 192 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextAligned : s.regs.rdi.toNat % 8 = 0
  actionAligned : s.regs.rsi.toNat % 8 = 0
  eventAligned : s.regs.rdx.toNat % 8 = 0
  regionsValid : ∀ r ∈ [frame s.regs.rsp, returnSlot s.regs.rsp, context s,
    actionRegion s action, eventRegion s], Region.Valid r
  codeApart : ∀ r ∈ [frame s.regs.rsp, eventRegion s],
    (text s.rip).Disjoint r ∧ (childText s.rip).Disjoint r
  readsApart : ∀ r ∈ [returnSlot s.regs.rsp, context s, actionRegion s action],
    r.Disjoint (frame s.regs.rsp) ∧ r.Disjoint (eventRegion s)
  outputApart : (frame s.regs.rsp).Disjoint (eventRegion s)
  codeGrant : ∀ a, (text s.rip).Contains a ∨ (childText s.rip).Contains a →
    g.executable a ∧ canonical a = true
  readGrant : ∀ a, reads s action a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, writes s a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬ (text s.rip).Contains (continuation s) ∧ ¬ (childText s.rip).Contains (continuation s)
  owns : Owns table socket
  checkedAction : action.WellFormed
  socketEncoding : encodeSocket s socket
  actionEncoding : encodeAction s action

structure SendCompletion where
  reply : Completion
  savedFlags : Val

def replyRegister : Completion → Val
  | .accepted count => BitVec.ofNat 64 count
  | .rejected error => -error.toBitVec.zeroExtend 64

def completeSend (c : SendCompletion) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := replyRegister c.reply, rcx := s.rip + 2, r11 := c.savedFlags}
    rip := s.rip + 2}

def EnvironmentReady (socket : Socket) (action : Action) (c : SendCompletion) : Prop :=
  ∀ request, route .linux socket action = .issue request → c.reply.Valid .linux request

structure SendCall where
  number : Val
  descriptor : Val
  payloadAddress : Val
  payloadLength : Val
  flags : Val
  destinationAddress : Val
  destinationLength : Val
  deriving DecidableEq

def arguments (s : Cpu) : SendCall :=
  ⟨s.regs.rax, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.r10, s.regs.r8, s.regs.r9⟩

structure SendEffect where
  call : SendCall
  payload : List UInt8
  destination : List UInt8
  completion : Completion
  deriving DecidableEq

def transferred (c : SendCompletion) (s : Cpu) : SendEffect :=
  ⟨arguments s, readBytes s.mem s.regs.rsi s.regs.rdx.toNat,
    readBytes s.mem s.regs.r8 s.regs.r9.toNat, c.reply⟩

inductive Observation where
  | ordinary (access : Access)
  | child (access : Access)
  | send (pc : Val) (call : SendCall)

def observe (s : Cpu) (instr : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 instr.len
  match instr.op with
  | .bin .cmp sz (.mem a) _ | .mov sz (.reg _) (.mem a) =>
    ⟨s.rip, instr.len, some (a.addr s next, sz.bytes), none⟩
  | .mov sz (.mem a) _ => ⟨s.rip, instr.len, none, some (a.addr s next, sz.bytes)⟩
  | .push _ _ | .call _ => ⟨s.rip, instr.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop _ _ | .ret => ⟨s.rip, instr.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instr.len, none, none⟩

/-- Byte-fetch and execute any finite caller prefix. The user steps, including
the actual call instruction, use the pinned x86 semantics. A separate constructor
splices in the checked child execution starting at its reached target. -/
inductive Replay (c : SendCompletion) (base stop : Val) :
    Cpu → List Observation → List SendEffect → Cpu → Prop where
  | done (s : Cpu) : Replay c base stop s [] [] s
  | ordinary {s t u : Cpu} {trace : List Observation} {effects : List SendEffect}
      (i : Site) (instr : Instr) (live : s.ms = none) (running : s.rip ≠ stop)
      (pc : s.rip = pcAt base i)
      (bytes : fetch s (width i) = bytesAt i)
      (decoded : decode (fetch s (width i)) = some (.user instr))
      (retired : step instr s = t)
      (tail : Replay c base stop t trace effects u) :
      Replay c base stop s (.ordinary (observe s instr) :: trace) effects u
  | child {s t u : Cpu} {trace : List Observation} {events : List Access}
      {effects : List SendEffect}
      (pc : s.rip = childBase base) (running : s.rip ≠ stop)
      (completed : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase base) (base + 81) s events t)
      (tail : Replay c base stop t trace effects u) :
      Replay c base stop s (events.map Observation.child ++ trace) effects u
  | syscall {s u : Cpu} {trace : List Observation} {effects : List SendEffect}
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base trapSite)
      (bytes : fetch s 2 = bytesAt trapSite) (decoded : decode (fetch s 2) = some .sendTrap)
      (tail : Replay c base stop (completeSend c s) trace effects u) :
      Replay c base stop s (.send s.rip (arguments s) :: trace) (transferred c s :: effects) u

def Finished (c : SendCompletion) (s t : Cpu) (trace : List Observation) (effects : List SendEffect) : Prop :=
  Replay c s.rip (continuation s) s trace effects t ∧ t.rip = continuation s

end Discv5.ShellSend.X86_64.Linux
