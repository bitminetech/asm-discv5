import Models.Discv5ShellClockARM64WindowsImage
import Requirements.Discv5ShellNowARM64Windows

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)

structure RandomCompletion where
  status : BitVec 32
  bytes : List UInt8
  bounded : bytes.length ≤ 32
  successComplete : status = 0 → bytes.length = 32
  scratch : BitVec 5 → BitVec 64
  vectors : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32

def randomMemory (c : RandomCompletion) (m : Memory) (address : Address) : Memory :=
  c.bytes.zipIdx.foldl (fun mem (byte, i) => mem.write8 (address + BitVec.ofNat 64 i) byte.toBitVec) m

def RandomCompletion.state (c : RandomCompletion) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    mem := randomMemory c s.mem (s.readReg64 .x1)
    regs := ⟨fun i => if i = 0 then c.status.zeroExtend 64
      else if i.toNat < 18 ∨ i = 30 then c.scratch i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (c.vectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else c.vectors i⟩
    pstate := c.flags, fpsr := c.fpsr}

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)
def childBase (base : Address) : Address := base - 80#64
def importPC (base : Address) : Address := sitePC base 14 + 0xd88#64
def slot (base : Address) : Address := (importPC base &&& 0xfffffffffffff000#64) + 0x1000#64 + 0xb58#64
def continuation (s : State) : Address := s.readReg64 .lr
def destination (s : State) : Address := s.readReg64 .x0
def frame (s : State) : Region := ⟨s.sp - 64#64, 64⟩
def childFrame (s : State) : Region := ⟨s.sp - 144#64, 80⟩
def tick (s : State) : Region := ⟨destination s, 40⟩
def code (s : State) : Region := ⟨s.pc, 92⟩
def childCode (s : State) : Region := ⟨childBase s.pc, 68⟩
def importCode (s : State) : Region := ⟨importPC s.pc, 12⟩
def importSlot (s : State) : Region := ⟨slot s.pc, 8⟩
def clockImportCode (s : State) : Region := ⟨Discv5.ShellNow.ARM64.System.importPC .windows (childBase s.pc), 12⟩
def clockImportSlot (s : State) : Region := ⟨Discv5.ShellNow.ARM64.System.slot .windows (childBase s.pc), 8⟩
def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def CallPermitted (s : State) (dest : Address) : Prop :=
  s.readReg64 .x0 = 0#64 ∧ s.readReg64 .x1 = dest + 8#64 ∧
  s.readReg64 .x2 = 32#64 ∧ s.readReg64 .x3 = 2#64 ∧
  s.mem.canWrite (dest + 8#64) 32 = true

/-- Code, child and loader-owned API slots remain stable while the caller
loans its stack and 40-byte tick, and both named APIs complete synchronously. -/
structure Entry (clockAPI rngAPI : Address) (s : State) : Prop where
  main : Loaded words s.pc s.mem
  child : Loaded (Discv5.ShellNow.ARM64.System.words .windows) (childBase s.pc) s.mem
  clockThunk : Loaded (Discv5.ShellNow.ARM64.System.importWords .windows)
    (Discv5.ShellNow.ARM64.System.importPC .windows (childBase s.pc)) s.mem
  rngThunk : Loaded importWords (importPC s.pc) s.mem
  running : s.status = .Running
  codeRoom : 80 ≤ s.pc.toNat
  stackRoom : 144 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  tickAligned : (destination s).toNat % 8 = 0
  codeValid : (code s).Valid
  childValid : (childCode s).Valid
  frameValid : (frame s).Valid
  childFrameValid : (childFrame s).Valid
  tickValid : (tick s).Valid
  importValid : (importCode s).Valid
  slotValid : (importSlot s).Valid
  clockImportValid : (clockImportCode s).Valid
  clockSlotValid : (clockImportSlot s).Valid
  frameRead : s.mem.canRead (frame s).base 64 = true
  frameWrite : s.mem.canWrite (frame s).base 64 = true
  childRead : s.mem.canRead (childFrame s).base 80 = true
  childWrite : s.mem.canWrite (childFrame s).base 80 = true
  tickWrite : s.mem.canWrite (tick s).base 40 = true
  rngSlotRead : s.mem.canRead (slot s.pc) 8 = true
  rngAddress : s.mem.read64 (slot s.pc) = rngAPI
  rngExecutable : s.mem.canExec rngAPI 4 = true
  rngAligned : rngAPI.toNat % 4 = 0
  rngOutside : ¬ (code s).Contains rngAPI ∧ ¬ (childCode s).Contains rngAPI ∧ ¬ (importCode s).Contains rngAPI
  clockSlotRead : s.mem.canRead (Discv5.ShellNow.ARM64.System.slot .windows (childBase s.pc)) 8 = true
  clockAddress : s.mem.read64 (Discv5.ShellNow.ARM64.System.slot .windows (childBase s.pc)) = clockAPI
  clockExecutable : s.mem.canExec clockAPI 4 = true
  clockAligned : clockAPI.toNat % 4 = 0
  clockOutside : ¬ (childCode s).Contains clockAPI ∧ ¬ (clockImportCode s).Contains clockAPI
  stable : ∀ r ∈ [frame s, childFrame s, tick s],
    (code s).Disjoint r ∧ (childCode s).Disjoint r ∧ (importCode s).Disjoint r ∧ (importSlot s).Disjoint r ∧
    (clockImportCode s).Disjoint r ∧ (clockImportSlot s).Disjoint r
  callerImportApart : (code s).Disjoint (importCode s)
  childImportApart : (childCode s).Disjoint (importCode s)
  framesApart : (frame s).Disjoint (childFrame s)
  tickFrameApart : (tick s).Disjoint (frame s)
  tickChildApart : (tick s).Disjoint (childFrame s)
  childReturnOutside : ¬ (clockImportCode s).Contains (sitePC s.pc 8) ∧ sitePC s.pc 8 ≠ clockAPI
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  returnOutside : ¬ (code s).Contains (continuation s) ∧ ¬ (childCode s).Contains (continuation s) ∧
    ¬ (importCode s).Contains (continuation s) ∧ continuation s ≠ rngAPI

structure RandomEvent where
  handle : Address
  destination : Address
  length : Address
  flags : Address
  touched : List Address
  deriving DecidableEq

structure Observation where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  random : Option RandomEvent
  deriving DecidableEq

def observe (s : State) (i : Instr) : Observation :=
  match i with
  | .ldr _ w _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, w.bytes), none, none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16), none⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none, none⟩
  | _ => ⟨s.pc, none, none, none⟩

def rngEvent (c : RandomCompletion) (s : State) : Observation :=
  ⟨s.pc, none, none, some ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3,
    c.bytes.zipIdx.map (fun (_, i) => s.readReg64 .x1 + BitVec.ofNat 64 i)⟩⟩

/-- Actual caller and import-thunk instructions, with a single synchronous
named BCrypt completion at the loader-resolved API entry. -/
inductive Replay (base stop api dest : Address) (c : RandomCompletion) : State → List Observation → State → Prop where
  | done (s : State) : Replay base stop api dest c s [] s
  | ordinary {s t : State} {ins : Instr} {events : List Observation} (site : Fin 23) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base site.val →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay base stop api dest c ((program base).evalInst ins s) events t →
      Replay base stop api dest c s (observe s ins :: events) t
  | thunk {s t : State} {ins : Instr} {events : List Observation} (site : Fin 3) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC (importPC base) site.val →
      (Program.ofWords (importPC base) importWords [] noSyscalls).fetchMem s.mem s.pc = some ins →
      Replay base stop api dest c ((Program.ofWords (importPC base) importWords [] noSyscalls).evalInst ins s) events t →
      Replay base stop api dest c s (observe s ins :: events) t
  | boundary {s t : State} {events : List Observation} :
      s.status = .Running → s.pc ≠ stop → s.pc = api → s.readReg64 .lr = sitePC base 15 →
      CallPermitted s dest → Replay base stop api dest c (c.state s) events t →
      Replay base stop api dest c s (rngEvent c s :: events) t

structure Transcript where
  before : List Observation
  clock : List Discv5.ShellNow.ARM64.System.Observation
  after : List Observation

def Transcript.length (t : Transcript) : Nat := t.before.length + t.clock.length + t.after.length

inductive Completed (s : State) (clockAPI rngAPI : Address)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion) : State → Transcript → Prop where
  | returned {a b t : State} {before after : List Observation}
      {clockEvents : List Discv5.ShellNow.ARM64.System.Observation} :
      Replay s.pc (continuation s) rngAPI (destination s) random s before a → a.pc = childBase s.pc →
      Discv5.ShellNow.ARM64.System.Returned .windows a.pc clockAPI (sitePC s.pc 8) clock a clockEvents b →
      Replay s.pc (continuation s) rngAPI (destination s) random b after t → t.pc = continuation s →
      Completed s clockAPI rngAPI clock random t ⟨before, clockEvents, after⟩
end Discv5.ShellClock.ARM64.Windows
