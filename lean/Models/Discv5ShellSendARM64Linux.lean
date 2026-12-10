import Models.Discv5ShellSendARM64LinuxImage
import Requirements.Discv5ShellSockaddrARM64Linux
import Reference.Discv5ShellSend

namespace Discv5.ShellSend.ARM64.Linux

open Arm64 Discv5.Baseline

abbrev Site := Fin 42

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)
def childBase (base : Address) : Address := base - 832#64
def childReturn (base : Address) : Address := sitePC base 21
def continuation (s : State) : Address := s.readReg64 .lr
def code (s : State) : Region := ⟨s.pc, 168⟩
def childCode (s : State) : Region := ⟨childBase s.pc, 148⟩
def frame (s : State) : Region := ⟨s.sp - 192#64, 192⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def actionStorage (s : State) : Action → Region
  | .other _ => ⟨s.readReg64 .x1, 16⟩
  | .send _ bytes => ⟨s.readReg64 .x1, 56 + bytes.length⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 24⟩
def sockaddrAddress (s : State) : Address := (frame s).base + 64#64

def readBytes (m : Memory) (first : Address) (length : Nat) : List UInt8 :=
  (List.range length).map fun i => UInt8.ofBitVec (m.read8 (first + BitVec.ofNat 64 i))

def encodeSocket (s : State) (socket : Socket) : Prop :=
  s.mem.read64 (context s).base = socket.descriptor.toBitVec ∧
  s.mem.read64 ((context s).base + 8#64) = socket.family.toBitVec

def encodeAction (s : State) : Action → Prop
  | .other kind => s.mem.read64 (s.readReg64 .x1 + 8#64) = kind.toBitVec
  | .send endpoint bytes =>
    s.mem.read64 (s.readReg64 .x1 + 8#64) = 1#64 ∧
    Discv5.ShellSockaddr.ARM64.Encoded (s.writeReg64 .x0 (s.readReg64 .x1 + 16#64)) endpoint ∧
    s.mem.read64 (s.readReg64 .x1 + 48#64) = BitVec.ofNat 64 bytes.length ∧
    readBytes s.mem (s.readReg64 .x1 + 56#64) bytes.length = bytes

def encodeEvent (initial finished : State) (event : SentEvent) : Prop :=
  finished.mem.read64 (eventStorage initial).base = event.size.toBitVec ∧
  finished.mem.read64 ((eventStorage initial).base + 8#64) = event.kind.toBitVec ∧
  finished.mem.read64 ((eventStorage initial).base + 16#64) = event.error.toBitVec

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

def readable (s : State) (action : Action) (a : Address) : Prop :=
  (frame s).Contains a ∨ (context s).Contains a ∨ (actionStorage s action).Contains a

def writable (s : State) (a : Address) : Prop :=
  (frame s).Contains a ∨ (eventStorage s).Contains a

structure Entry (table : DescriptorTable) (socket : Socket) (action : Action) (s : State) : Prop where
  running : s.status = .Running
  image : ImageLoaded s.pc s.mem
  childImage : Discv5.ShellSockaddr.ARM64.ImageLoaded .linux (childBase s.pc) s.mem
  codeRoom : 832 ≤ s.pc.toNat
  stackRoom : 192 ≤ s.sp.toNat
  codeValid : (code s).Valid
  childCodeValid : (childCode s).Valid
  stackAligned : s.sp.toNat % 16 = 0
  contextAligned : (context s).base.toNat % 8 = 0
  actionAligned : (actionStorage s action).base.toNat % 8 = 0
  eventAligned : (eventStorage s).base.toNat % 8 = 0
  valid : ∀ r ∈ [frame s, context s, actionStorage s action, eventStorage s], r.Valid
  apart : (frame s).Disjoint (eventStorage s)
  writesApart : ∀ r ∈ [frame s, eventStorage s],
    (code s).Disjoint r ∧ (childCode s).Disjoint r ∧
    (context s).Disjoint r ∧ (actionStorage s action).Disjoint r
  read : ∀ r ∈ [frame s, context s, actionStorage s action], s.mem.canRead r.base r.size = true
  write : ∀ r ∈ [frame s, eventStorage s], s.mem.canWrite r.base r.size = true
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  returnOutside : ¬ (code s).Contains (continuation s) ∧ ¬ (childCode s).Contains (continuation s)
  returnStable : ∀ i < 4, ¬writable s (continuation s + BitVec.ofNat 64 i)
  owns : Owns table socket
  wellFormed : action.WellFormed
  socketEncoding : encodeSocket s socket
  actionEncoding : encodeAction s action

structure SendCall where
  number : Address
  descriptor : Address
  payloadAddress : Address
  payloadLength : Address
  flags : Address
  destinationAddress : Address
  destinationLength : Address
  deriving DecidableEq

def arguments (s : State) : SendCall :=
  ⟨s.readReg64 (.gpr 8), s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2,
    s.readReg64 (.gpr 3), s.readReg64 (.gpr 4), s.readReg64 (.gpr 5)⟩

structure SendEffect where
  call : SendCall
  payload : List UInt8
  destination : List UInt8
  completion : Completion
  deriving DecidableEq

def transferred (c : Completion) (s : State) : SendEffect :=
  let call := arguments s
  ⟨call, readBytes s.mem call.payloadAddress call.payloadLength.toNat,
    readBytes s.mem call.destinationAddress call.destinationLength.toNat, c⟩

def reply (c : Completion) : Address :=
  match c with
  | .accepted count => BitVec.ofNat 64 count
  | .rejected errno => -errno.toBitVec.zeroExtend 64

def sendBoundary (c : Completion) (s : State) : State :=
  let call := arguments s
  if call.number = 206#64 ∧ call.flags = 0#64 ∧
    s.mem.canRead call.payloadAddress call.payloadLength.toNat = true ∧
    s.mem.canRead call.destinationAddress call.destinationLength.toNat = true then
    (s.writeReg64 .x0 (reply c)).advancePC
  else s.setStatus (.Exception "invalid sendto boundary")

def program (base : Address) (c : Completion) : Program :=
  Program.ofWords base words [] (sendBoundary c)

def EnvironmentReady (socket : Socket) (action : Action) (c : Completion) : Prop :=
  ∀ request, route .linux socket action = .issue request → c.Valid .linux request

inductive Observation where
  | ordinary (access : Discv5.ShellSockaddr.ARM64.Observation)
  | child (access : Discv5.ShellSockaddr.ARM64.Observation)
  | send (pc : Address) (call : SendCall)
  deriving DecidableEq

def observe (s : State) (instr : Instr) : Observation :=
  match instr with
  | .system false 0 => .send s.pc (arguments s)
  | _ => .ordinary (Discv5.ShellSockaddr.ARM64.observe instr s)

def effects (c : Completion) (s : State) (instr : Instr) : List SendEffect :=
  match instr with
  | .system false 0 => [transferred c s]
  | _ => []

inductive Replay (c : Completion) (base stop : Address) :
    State → List Observation → List SendEffect → State → Prop where
  | done (s) : Replay c base stop s [] [] s
  | step {s t trace sent ins} (i : Site) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base i.val →
      (program base c).fetchMem s.mem s.pc = some ins →
      Replay c base stop ((program base c).evalInst ins s) trace sent t →
      Replay c base stop s (observe s ins :: trace) (effects c s ins ++ sent) t
  | child {s u t events trace sent} :
      s.pc = childBase base → s.pc ≠ stop →
      Discv5.ShellSockaddr.ARM64.Completed .linux (childBase base) (childReturn base) s events u →
      Replay c base stop u trace sent t →
      Replay c base stop s (events.map Observation.child ++ trace) sent t

def Finished (c : Completion) (s t : State) (trace : List Observation) (sent : List SendEffect) : Prop :=
  Replay c s.pc (continuation s) s trace sent t ∧ t.pc = continuation s

end Discv5.ShellSend.ARM64.Linux
