import Models.Discv5ShellSendARM64WindowsImage
import Requirements.Discv5ShellSockaddrARM64Windows
import Reference.Discv5ShellSend

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline

abbrev Site := Fin 43

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)
def childBase (base : Address) : Address := base - 864#64
def childReturn (base : Address) : Address := sitePC base 22
def continuation (s : State) : Address := s.readReg64 .lr
def code (s : State) : Region := ⟨s.pc, 172⟩
def childCode (s : State) : Region := ⟨childBase s.pc, 148⟩
def frame (s : State) : Region := ⟨s.sp - 192#64, 192⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def actionStorage (s : State) : Action → Region
  | .other _ => ⟨s.readReg64 .x1, 16⟩
  | .send _ bytes => ⟨s.readReg64 .x1, 56 + bytes.length⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 24⟩
def sockaddrAddress (s : State) : Address := (frame s).base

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

def sendThunk (base : Address) : Address := base + 3180#64
def errorThunk (base : Address) : Address := base + 3156#64
def sendSlot (base : Address) : Address :=
  (sendThunk base &&& 0xfffffffffffff000#64) + 0x1ba8#64
def errorSlot (base : Address) : Address :=
  (errorThunk base &&& 0xfffffffffffff000#64) + 0x1b70#64

def ImportLoaded (words : List (BitVec 32)) (thunk slot api : Address) (m : Memory) : Prop :=
  (∀ i : Fin 3, let pc := sitePC thunk i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!) ∧
  m.canRead slot 8 = true ∧ m.read64 slot = api ∧
  api.toNat % 4 = 0 ∧ m.canExec api 4 = true

def imports (base : Address) : List Region :=
  [⟨sendThunk base, 12⟩, ⟨errorThunk base, 12⟩, ⟨sendSlot base, 8⟩, ⟨errorSlot base, 8⟩]

structure Entry (sendAPI errorAPI : Address) (table : DescriptorTable) (socket : Socket) (action : Action) (s : State) : Prop where
  sendLoaded : ImportLoaded sendWords (sendThunk s.pc) (sendSlot s.pc) sendAPI s.mem
  errorLoaded : ImportLoaded errorWords (errorThunk s.pc) (errorSlot s.pc) errorAPI s.mem
  importValid : ∀ r ∈ imports s.pc, r.Valid
  importStable : ∀ r ∈ imports s.pc, ∀ w ∈ [frame s, eventStorage s], r.Disjoint w
  importCodeApart : ∀ r ∈ imports s.pc, r.Disjoint (code s) ∧ r.Disjoint (childCode s)
  importAPIOutside : ∀ r ∈ code s :: childCode s :: imports s.pc,
    ¬r.Contains sendAPI ∧ ¬r.Contains errorAPI
  distinctAPIs : sendAPI ≠ errorAPI
  apiStable : ∀ i < 4, ¬writable s (sendAPI + BitVec.ofNat 64 i) ∧
    ¬writable s (errorAPI + BitVec.ofNat 64 i)
  returnImportOutside : ∀ r ∈ imports s.pc, ¬r.Contains (continuation s)
  returnDifferent : continuation s ≠ sendAPI ∧ continuation s ≠ errorAPI
  running : s.status = .Running
  image : ImageLoaded s.pc s.mem
  childImage : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows (childBase s.pc) s.mem
  codeRoom : 864 ≤ s.pc.toNat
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
  descriptor : Address
  payloadAddress : Address
  payloadLength : BitVec 32
  flags : BitVec 32
  destinationAddress : Address
  destinationLength : BitVec 32
  deriving DecidableEq

def arguments (s : State) : SendCall :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, (s.readReg64 .x2).truncate 32,
    (s.readReg64 (.gpr 3)).truncate 32, s.readReg64 (.gpr 4), (s.readReg64 (.gpr 5)).truncate 32⟩

def SendCall.Permitted (call : SendCall) (m : Memory) : Prop :=
  call.flags = 0 ∧ m.canRead call.payloadAddress call.payloadLength.toNat = true ∧
    m.canRead call.destinationAddress call.destinationLength.toNat = true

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

def reply (c : Completion) : BitVec 32 :=
  match c with
  | .accepted count => BitVec.ofNat 32 count
  | .rejected _ => 0xffffffff#32

structure Volatile where
  gpr : BitVec 5 → BitVec 64
  simd : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32
  upperResult : BitVec 32

def Volatile.return (abi : Volatile) (value : BitVec 32) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    regs := ⟨fun i => if i = 0 then abi.upperResult ++ value
      else if i.toNat < 18 ∨ i = 30 then abi.gpr i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (abi.simd i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else abi.simd i⟩
    pstate := abi.flags, fpsr := abi.fpsr}

structure Environment where
  completion : Completion
  sendClobber : Volatile
  errorClobber : Volatile

def Environment.Ready (env : Environment) (socket : Socket) (action : Action) : Prop :=
  ∀ request, route .windows socket action = .issue request → env.completion.Valid .windows request

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

inductive Observation where
  | ordinary (access : Discv5.ShellSockaddr.ARM64.Observation)
  | child (access : Discv5.ShellSockaddr.ARM64.Observation)
  | send (pc : Address) (call : SendCall)
  | getError (pc : Address)
  deriving DecidableEq

inductive Import where
  | sendto | getError
  deriving DecidableEq

def thunkPC (base : Address) : Import → Address
  | .sendto => sendThunk base
  | .getError => errorThunk base

def thunkWords : Import → List (BitVec 32)
  | .sendto => sendWords
  | .getError => errorWords

def thunkProgram (base : Address) (name : Import) : Program :=
  Program.ofWords (thunkPC base name) (thunkWords name) [] noSyscalls

inductive ErrorState where
  | idle | success | pending (value : UInt32) | reported
  deriving DecidableEq

def errorAfter (c : Completion) : ErrorState :=
  match c with
  | .accepted _ => .success
  | .rejected value => .pending value

inductive Replay (env : Environment) (base stop sendAPI errorAPI : Address) :
    ErrorState → State → List Observation → List SendEffect → ErrorState → State → Prop where
  | done (phase s) : Replay env base stop sendAPI errorAPI phase s [] [] phase s
  | step {phase final s t trace sent ins} (i : Site) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base i.val →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay env base stop sendAPI errorAPI phase ((program base).evalInst ins s) trace sent final t →
      Replay env base stop sendAPI errorAPI phase s
        (.ordinary (Discv5.ShellSockaddr.ARM64.observe ins s) :: trace) sent final t
  | thunk {phase final s t trace sent ins} (name : Import) (i : Fin 3) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC (thunkPC base name) i.val →
      (thunkProgram base name).fetchMem s.mem s.pc = some ins →
      Replay env base stop sendAPI errorAPI phase ((thunkProgram base name).evalInst ins s) trace sent final t →
      Replay env base stop sendAPI errorAPI phase s
        (.ordinary (Discv5.ShellSockaddr.ARM64.observe ins s) :: trace) sent final t
  | child {phase final s u t events trace sent} :
      s.pc = childBase base → s.pc ≠ stop →
      Discv5.ShellSockaddr.ARM64.Completed .windows (childBase base) (childReturn base) s events u →
      Replay env base stop sendAPI errorAPI phase u trace sent final t →
      Replay env base stop sendAPI errorAPI phase s (events.map Observation.child ++ trace) sent final t
  | send {s t trace sent final} :
      s.status = .Running → s.pc ≠ stop → s.pc = sendAPI → s.readReg64 .lr = sitePC base 31 →
      (arguments s).Permitted s.mem →
      Replay env base stop sendAPI errorAPI (errorAfter env.completion)
        (env.sendClobber.return (reply env.completion) s) trace sent final t →
      Replay env base stop sendAPI errorAPI .idle s
        (.send s.pc (arguments s) :: trace) (transferred env.completion s :: sent) final t
  | getError {s t trace sent value final} :
      s.status = .Running → s.pc ≠ stop → s.pc = errorAPI → s.readReg64 .lr = sitePC base 34 →
      Replay env base stop sendAPI errorAPI .reported (env.errorClobber.return value.toBitVec s)
        trace sent final t →
      Replay env base stop sendAPI errorAPI (.pending value) s (.getError s.pc :: trace) sent final t

end Discv5.ShellSend.ARM64.Windows
