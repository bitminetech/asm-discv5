import Models.Discv5ShellNowARM64SystemImages
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellNowSystem

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)

inductive ClockCall where
  | queryInterruptTimePrecise
  | clockGettimeNsec (id : Address)
  deriving DecidableEq

def clockCall : Target → ClockCall
  | .windows => .queryInterruptTimePrecise
  | .macos => .clockGettimeNsec 4

def result (target : Target) (raw : Address) : Address :=
  match target with
  | .windows => Discv5.ShellNow.System.reference (.windowsInterruptTime raw)
  | .macos => Discv5.ShellNow.System.reference (.macosNanoseconds raw)

def stack (s : State) : Address := s.sp - 64#64
def output (s : State) : Address := stack s - 16#64

abbrev frameStart (target : Target) (s : State) : Address :=
  match target with
  | .windows => output s
  | .macos => stack s

abbrev frameExtent : Target → Nat
  | .windows => 80
  | .macos => 64

abbrev FrameByte (target : Target) (s : State) (a : Address) : Prop :=
  match target with
  | .windows => Within (stack s) 64 a ∨ Within (output s) 8 a
  | .macos => Within (stack s) 64 a

def continuation (s : State) : Address := s.readReg64 .lr
def mainRegion (target : Target) (s : State) : Region := ⟨s.pc, (image target).length⟩
def importRegion (target : Target) (s : State) : Region := ⟨importPC target s.pc, 12⟩
def slotRegion (target : Target) (s : State) : Region := ⟨slot target s.pc, 8⟩

/-- The system loader binds the readable import slot to the named platform
clock API. The loaded thunk remains in the verified instruction stream.
The abstract API transition begins after the thunk transfers control to
the resolved address and eventually returns synchronously through the caller link.
The caller owns the 64-byte stack region exclusively until return, and
the loaded code and the resolved import slot stay immutable.
Windows also reserves 16 bytes below the saved registers and loans its first eight bytes
to the synchronous API. Its writes complete before return. -/
structure Entry (target : Target) (api : Address) (s : State) : Prop where
  main : Loaded (words target) s.pc s.mem
  imported : Loaded (importWords target) (importPC target s.pc) s.mem
  running : s.status = .Running
  mainValid : (mainRegion target s).Valid
  importValid : (importRegion target s).Valid
  slotValid : (slotRegion target s).Valid
  readSlot : s.mem.canRead (slot target s.pc) 8 = true
  address : s.mem.read64 (slot target s.pc) = api
  apiExecutable : s.mem.canExec api 4 = true
  apiAligned : api.toNat % 4 = 0
  apiOutside : ¬ (mainRegion target s).Contains api ∧ ¬ (importRegion target s).Contains api
  lower : frameExtent target ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (frameStart target s) (frameExtent target) = true
  stackWrite : s.mem.canWrite (frameStart target s) (frameExtent target) = true
  stackApart : ∀ a, Within (frameStart target s) (frameExtent target) a →
    ¬ (mainRegion target s).Contains a ∧ ¬ (importRegion target s).Contains a ∧ ¬ (slotRegion target s).Contains a
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationOutside : ¬ (mainRegion target s).Contains (continuation s) ∧
    ¬ (importRegion target s).Contains (continuation s) ∧ continuation s ≠ api

structure Observation where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  call : Option ClockCall
  deriving DecidableEq

def observe (ins : Instr) (s : State) : Observation :=
  match ins with
  | .ldr _ w _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, w.bytes), none, none⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none, none⟩
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16), none⟩
  | _ => ⟨s.pc, none, none, none⟩

/-- A synchronous named API completion. macOS returns its sample in x0.
Windows stores its sample in the eight-byte loan and may clobber x0.
The boundary preserves the callee-saved AAPCS64 state. -/
structure Completion where
  value : Address
  scratch : BitVec 5 → BitVec 64
  vectors : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32

def Completion.state (c : Completion) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    regs := ⟨fun i =>
      if i = 0 then c.value else if i.toNat < 18 ∨ i = 30 then c.scratch i else s.regs.read i⟩
    vregs := ⟨fun i =>
      if 8 ≤ i.toNat ∧ i.toNat < 16 then
        (c.vectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64
      else c.vectors i⟩
    pstate := c.flags
    fpsr := c.fpsr }

def Completion.stateFor (target : Target) (c : Completion) (s : State) : State :=
  match target with
  | .macos => c.state s
  | .windows => (((c.state s).writeReg64 .x0 (c.scratch 0)).setMem
      (s.mem.write64 (s.readReg64 .x0) c.value))

def boundaryWrite (target : Target) (p : Address) : Option (Address × Nat) :=
  match target with
  | .macos => none
  | .windows => some (p, 8)

def boundaryObservation (target : Target) (s : State) : Observation :=
  ⟨s.pc, none, boundaryWrite target (s.readReg64 .x0), some (clockCall target)⟩

def CallPermitted (target : Target) (s : State) : Prop :=
  match target with
  | .windows => s.readReg64 .x0 = s.sp
  | .macos => s.readReg64 .x0 = 4#64

inductive Returned (target : Target) (base api stop : Address) (c : Completion) :
    State → List Observation → State → Prop
  | done {s : State} (atReturn : s.pc = stop) : Returned target base api stop c s [] s
  | instruction {s t : State} {ins : Instr} {events : List Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop) (ordinary : s.pc ≠ api)
      (inCode : (mainRegion target {s with pc := base}).Contains s.pc ∨
        (importRegion target {s with pc := base}).Contains s.pc)
      (fetched : (program target base).fetchMem s.mem s.pc = some ins)
      (next : Returned target base api stop c ((program target base).evalInst ins s) events t) :
      Returned target base api stop c s (observe ins s :: events) t
  | boundary {s t : State} {events : List Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop)
      (atAPI : s.pc = api) (args : CallPermitted target s)
      (link : s.readReg64 .lr = resume target base)
      (next : Returned target base api stop c (c.stateFor target s) events t) :
      Returned target base api stop c s (boundaryObservation target s :: events) t

def ABI (s t : State) : Prop :=
  t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧
    (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
    (∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
      (t.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64)

def SamePublic (api apiOther : Address) (s u : State) : Prop :=
  s.pc = u.pc ∧ s.sp = u.sp ∧ continuation s = continuation u ∧ api = apiOther

def ReadRegion (target : Target) (s : State) (a : Address) (width : Nat) : Prop :=
  match target with
  | .windows => Span (stack s) 64 a width ∨ Span (slot target s.pc) 8 a width ∨ Span (output s) 8 a width
  | .macos => Span (stack s) 64 a width ∨ Span (slot target s.pc) 8 a width

def WriteRegion (target : Target) (s : State) (a : Address) (width : Nat) : Prop :=
  match target with
  | .windows => Span (stack s) 64 a width ∨ Span (output s) 8 a width
  | .macos => Span (stack s) 64 a width

abbrev observationBound : Target → Nat
  | .windows => 21
  | .macos => 19

def Granted (target : Target) (api : Address) (s : State) (e : Observation) : Prop :=
  (e.call = none → ((Span s.pc (image target).length e.pc 4) ∨
      Span (importPC target s.pc) 12 e.pc 4) ∧ s.mem.canExec e.pc 4 = true) ∧
  (∀ a width, e.read = some (a, width) →
    ReadRegion target s a width ∧ s.mem.canRead a width = true) ∧
  (∀ a width, e.write = some (a, width) →
    WriteRegion target s a width ∧
      s.mem.canWrite a width = true) ∧
  (∀ call, e.call = some call → call = clockCall target ∧ e.pc = api)

def OutsideFrame (s t : State) (target : Target := .macos) : Prop := ∀ a, ¬ FrameByte target s a → t.mem.cells a = s.mem.cells a

def Effects (s t : State) : Prop :=
  {t with pc := 0, regs := RegFile.empty, vregs := VRegFile.empty, pstate := PState.zero, fpsr := 0, mem := Memory.empty} =
  {s with pc := 0, regs := RegFile.empty, vregs := VRegFile.empty, pstate := PState.zero, fpsr := 0, mem := Memory.empty}

def requirements (target : Target) : Requirements where
  image := image target ++ importImage target
  reference := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    t.readReg64 .x0 = result target c.value
  abi := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t → ABI s t
  memorySafety := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    (∀ event ∈ events, Granted target api s event) ∧ OutsideFrame s t target
  termination := ∀ api c s, Entry target api s → ∃ t events, Returned target s.pc api (continuation s) c s events t ∧
    events.length ≤ observationBound target ∧ ∀ v trace, Returned target s.pc api (continuation s) c s trace v → v = t ∧ trace = events
  concurrency := ∀ api c s u t events, Entry target api s → Entry target api u → SamePublic api api s u →
    Returned target s.pc api (continuation s) c s events t →
    ∃ v, Returned target u.pc api (continuation u) c u events v ∧ v.readReg64 .x0 = t.readReg64 .x0 ∧ OutsideFrame u v target
  publicTrace := ∀ api other c d s u t v events more, Entry target api s → Entry target other u →
    SamePublic api other s u → Returned target s.pc api (continuation s) c s events t →
    Returned target u.pc other (continuation u) d u more v → events = more
  disclosure := ∀ api other c d s u t v events more, Entry target api s → Entry target other u →
    SamePublic api other s u → c.value = d.value → Returned target s.pc api (continuation s) c s events t →
    Returned target u.pc other (continuation u) d u more v → t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ (cost : Observation → Nat) (divide : Address → Address → Nat)
      api other c d s u t v events more, Entry target api s → Entry target other u →
    SamePublic api other s u → c.value = d.value → Returned target s.pc api (continuation s) c s events t →
    Returned target u.pc other (continuation u) d u more v →
    ((events.filter (fun e => e.call.isNone)).map cost).sum + divide c.value (if target = .macos then 1000000 else 10000) =
      ((more.filter (fun e => e.call.isNone)).map cost).sum + divide d.value (if target = .macos then 1000000 else 10000)
  effects := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    Effects s t ∧ events.filterMap Observation.call = [clockCall target]

end Discv5.ShellNow.ARM64.System
