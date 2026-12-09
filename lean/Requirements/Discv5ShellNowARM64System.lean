import Models.Discv5ShellNowARM64SystemImages
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellNowSystem

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)

inductive ClockCall where
  | getTickCount64
  | clockGettimeNsec (id : Address)
  deriving DecidableEq

def clockCall : Target → ClockCall
  | .windows => .getTickCount64
  | .macos => .clockGettimeNsec 6

def result (target : Target) (raw : Address) : Address :=
  match target with
  | .windows => Discv5.ShellNow.System.reference (.windowsMilliseconds raw)
  | .macos => Discv5.ShellNow.System.reference (.macosNanoseconds raw)

def stack (s : State) : Address := s.sp - 64#64
def continuation (s : State) : Address := s.readReg64 .lr
def mainRegion (target : Target) (s : State) : Region := ⟨s.pc, (image target).length⟩
def importRegion (target : Target) (s : State) : Region := ⟨importPC target s.pc, 12⟩
def slotRegion (target : Target) (s : State) : Region := ⟨slot target s.pc, 8⟩

/-- The system loader binds the readable import slot to the named platform
clock API. The loaded thunk remains in the verified instruction stream.
The abstract API transition begins after the thunk transfers control to
the resolved address and eventually returns synchronously through the caller link.
The caller owns the 64-byte stack region exclusively until return, and
the loaded code and the resolved import slot stay immutable. -/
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
  lower : 64 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (stack s) 64 = true
  stackWrite : s.mem.canWrite (stack s) 64 = true
  stackApart : ∀ a, Within (stack s) 64 a →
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

/-- Synchronous named API result. The caller has no output buffer. Runtime
stack and TLS state belong to the system API. The boundary preserves the
library stack and the callee-preserved AAPCS64 state. -/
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

def CallPermitted (target : Target) (s : State) : Prop :=
  match target with
  | .windows => True
  | .macos => s.readReg64 .x0 = 6#64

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
      (next : Returned target base api stop c (c.state s) events t) :
      Returned target base api stop c s (⟨s.pc, none, none, some (clockCall target)⟩ :: events) t

def ABI (s t : State) : Prop :=
  t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧
    (∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
    (∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
      (t.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64)

def SamePublic (api apiOther : Address) (s u : State) : Prop :=
  s.pc = u.pc ∧ s.sp = u.sp ∧ continuation s = continuation u ∧ api = apiOther

def Granted (target : Target) (api : Address) (s : State) (e : Observation) : Prop :=
  (e.call = none → ((Span s.pc (image target).length e.pc 4) ∨
      Span (importPC target s.pc) 12 e.pc 4) ∧ s.mem.canExec e.pc 4 = true) ∧
  (∀ a width, e.read = some (a, width) →
    (Span (stack s) 64 a width ∨ Span (slot target s.pc) 8 a width) ∧ s.mem.canRead a width = true) ∧
  (∀ a width, e.write = some (a, width) → Span (stack s) 64 a width ∧ s.mem.canWrite a width = true) ∧
  (∀ call, e.call = some call → call = clockCall target ∧ e.pc = api)

def OutsideFrame (s t : State) : Prop := ∀ a, ¬ Within (stack s) 64 a → t.mem.cells a = s.mem.cells a

def Effects (s t : State) : Prop :=
  {t with pc := 0, regs := RegFile.empty, vregs := VRegFile.empty, pstate := PState.zero, fpsr := 0, mem := Memory.empty} =
  {s with pc := 0, regs := RegFile.empty, vregs := VRegFile.empty, pstate := PState.zero, fpsr := 0, mem := Memory.empty}

def requirements (target : Target) : Requirements where
  image := image target ++ importImage target
  reference := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    t.readReg64 .x0 = result target c.value
  abi := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t → ABI s t
  memorySafety := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    (∀ event ∈ events, Granted target api s event) ∧ OutsideFrame s t
  termination := ∀ api c s, Entry target api s → ∃ t events, Returned target s.pc api (continuation s) c s events t ∧
    events.length ≤ 19 ∧ ∀ v trace, Returned target s.pc api (continuation s) c s trace v → v = t ∧ trace = events
  concurrency := ∀ api c s u t events, Entry target api s → Entry target api u → SamePublic api api s u →
    Returned target s.pc api (continuation s) c s events t →
    ∃ v, Returned target u.pc api (continuation u) c u events v ∧ v.readReg64 .x0 = t.readReg64 .x0 ∧ OutsideFrame u v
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
    ((events.filter (fun e => e.call.isNone)).map cost).sum + (if target = .macos then divide c.value 1000000 else 0) =
      ((more.filter (fun e => e.call.isNone)).map cost).sum + (if target = .macos then divide d.value 1000000 else 0)
  effects := ∀ api c s t events, Entry target api s → Returned target s.pc api (continuation s) c s events t →
    Effects s t ∧ events.filterMap Observation.call = [clockCall target]

end Discv5.ShellNow.ARM64.System
