import Models.Discv5ShellCloseARM64MacOSImage
import Requirements.Discv5ShellNowARM64System
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellCloseMacOS

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable Owns closed slot release replace)
open Discv5.ShellClose.MacOS (Binding Completion Close contextBorrow pending reference peerMayReplace)
open Discv5.ShellNow.ARM64.System (ABI Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Span Within)

structure Loader where
  closeAPI : Address
  binderAPI : Address
  binding : Binding

def frame (s : State) : Region := ⟨s.sp - 80, 80⟩
def context (s : State) : Address := s.readReg64 .x0
def continuation (s : State) : Address := s.readReg64 .lr
def resume (base : Address) : Address := base + 40

def codeRegions (base : Address) : List Region :=
  [⟨base, 72⟩, ⟨stubPC base, 12⟩, ⟨helperPC base, 8⟩, ⟨commonPC base, 24⟩]

def loaderData (base : Address) : List Region :=
  [⟨lazySlot base, 8⟩, ⟨helperPC base + 8, 4⟩, ⟨binderSlot base, 8⟩]

/-- The checked two-level namespace binds close to the libSystem noncancelable
entry and binder to the system dynamic loader. The import slot is loader-owned.
When the lazily loaded helper is selected, its inline word is the index of the
verified lazy-bind record. -/
structure Entry (loader : Loader) (owned : Option Socket) (table : DescriptorTable) (s : State) : Prop where
  main : Loaded words s.pc s.mem
  stub : Loaded stubWords (stubPC s.pc) s.mem
  helper : Loaded helperWords (helperPC s.pc) s.mem
  common : Loaded commonWords (commonPC s.pc) s.mem
  running : s.status = .Running
  contextValid : (Region.mk (context s) 64).Valid
  contextAligned : (context s).toNat % 8 = 0
  contextRead : s.mem.canRead (context s) 64 = true
  contextWrite : s.mem.canWrite (context s) 64 = true
  socketRead : s.mem.canRead (context s) 8 = true
  socketWrite : s.mem.canWrite (context s) 8 = true
  descriptor : s.mem.read64 (context s) = slot owned
  owns : Owns table owned
  stackRoom : 80 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (frame s).base 80 = true
  stackWrite : s.mem.canWrite (frame s).base 80 = true
  contextFrameApart : (Region.mk (context s) 64).Disjoint (frame s)
  stable : ∀ r ∈ codeRegions s.pc ++ loaderData s.pc,
    r.Valid ∧ r.Disjoint (frame s) ∧ r.Disjoint ⟨context s, 64⟩
  distinct : (codeRegions s.pc ++ loaderData s.pc).Pairwise Region.Disjoint
  slotRead : s.mem.canRead (lazySlot s.pc) 8 = true
  slotWritable : loader.binding = .unresolved → s.mem.canWrite (lazySlot s.pc) 8 = true
  slotBound : s.mem.read64 (lazySlot s.pc) = loader.binding.address (helperPC s.pc) loader.closeAPI
  indexRead : s.mem.canRead (helperPC s.pc + 8) 4 = true
  indexMatches : s.mem.read32 (helperPC s.pc + 8) = bindIndex
  binderRead : s.mem.canRead (binderSlot s.pc) 8 = true
  binderBound : s.mem.read64 (binderSlot s.pc) = loader.binderAPI
  executableReturns : ∀ a ∈ [continuation s, loader.closeAPI, loader.binderAPI],
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true ∧ ∀ r ∈ codeRegions s.pc, ¬ r.Contains a
  separateReturns : [continuation s, loader.closeAPI, loader.binderAPI].Nodup

structure Registers where
  scratch : BitVec 5 → BitVec 64
  vectors : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32
  binderScratch : BitVec 5 → BitVec 64
  binderVectors : BitVec 5 → BitVec 128
  binderFlags : PState
  binderFPSR : BitVec 32

def closeReturn (regs : Registers) (c : Completion) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    regs := ⟨fun i => if i = 0 then c.result.zeroExtend 64
      else if i.toNat < 18 ∨ i = 30 then regs.scratch i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (regs.vectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else regs.vectors i⟩
    pstate := regs.flags, fpsr := regs.fpsr}

def bindReturn (base closeAPI : Address) (regs : Registers) (s : State) : State :=
  {s with
    pc := closeAPI, sp := s.sp + 16, mem := s.mem.write64 (lazySlot base) closeAPI
    regs := ⟨fun i => if i ≠ 0 ∧ i.toNat < 18 then regs.binderScratch i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (regs.binderVectors i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else regs.binderVectors i⟩
    pstate := regs.binderFlags, fpsr := regs.binderFPSR}

inductive Operation where
  | resolve (index : BitVec 32) (cookie slot : Address)
  | close (fd : Address)
  deriving DecidableEq

structure Observation where
  pc : Address
  instruction : Option Instr
  reads : List (Address × Nat)
  writes : List (Address × Nat)
  operation : Option Operation
  deriving DecidableEq

def observe (s : State) (instruction : Instr) : Observation :=
  let pair := match instruction with
    | .ldr _ width _ _ mode => ([((evalAddrMode s mode).1, width.bytes)], [])
    | .ldrLit .W32 _ _ offset => ([(s.pc + offset, 4)], [])
    | .str width _ mode => ([], [((evalAddrMode s mode).1, width.bytes)])
    | .stp .W64 _ _ mode => ([], [((evalAddrMode s mode).1, 16)])
    | .ldp .W64 _ _ _ mode => ([((evalAddrMode s mode).1, 16)], [])
    | _ => ([], [])
  ⟨s.pc, some instruction, pair.1, pair.2, none⟩

def bindEvent (base : Address) (s : State) : Observation :=
  ⟨s.pc, none, [(s.sp, 16)], [(lazySlot base, 8)], some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩

def closeEvent (s : State) : Observation :=
  ⟨s.pc, none, [], [], some (.close (s.readReg64 .x0))⟩

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def BindArguments (base : Address) (s : State) : Prop :=
  s.readReg64 .lr = resume base ∧ s.mem.canRead s.sp 16 = true ∧
  s.mem.read64 s.sp = bindIndex.zeroExtend 64 ∧
  s.mem.read64 (s.sp + 8) = loaderCookie base ∧ s.mem.canWrite (lazySlot base) 8 = true

inductive Step (base stop : Address) (loader : Loader) (regs : Registers) (c : Completion) :
    State → Observation → State → Prop
  | instruction {s : State} {i : Instr}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (code : ∃ r ∈ codeRegions base, r.Contains s.pc)
      (fetched : (program base).fetchMem s.mem s.pc = some i) :
      Step base stop loader regs c s (observe s i) ((program base).evalInst i s)
  | bind {s : State} (live : s.status = .Running) (inside : s.pc ≠ stop)
      (atBinder : s.pc = loader.binderAPI) (args : BindArguments base s) :
      Step base stop loader regs c s (bindEvent base s) (bindReturn base loader.closeAPI regs s)
  | close {s : State} (live : s.status = .Running) (inside : s.pc ≠ stop)
      (atClose : s.pc = loader.closeAPI) (link : s.readReg64 .lr = resume base) :
      Step base stop loader regs c s (closeEvent s) (closeReturn regs c s)

inductive Prefix (base stop : Address) (loader : Loader) (regs : Registers) (c : Completion) :
    State → List Observation → State → Prop
  | empty (s : State) : Prefix base stop loader regs c s [] s
  | next {s t u : State} {e : Observation} {tail : List Observation}
      (step : Step base stop loader regs c s e t) (suffix : Prefix base stop loader regs c t tail u) :
      Prefix base stop loader regs c s (e :: tail) u

def Returned (base stop : Address) (loader : Loader) (regs : Registers) (c : Completion)
    (s : State) (events : List Observation) (t : State) : Prop :=
  Prefix base stop loader regs c s events t ∧ t.pc = stop

def readRegions (s : State) : List Region :=
  [frame s, ⟨context s,8⟩] ++ loaderData s.pc

def writeRegions (s : State) : List Region :=
  [frame s, ⟨lazySlot s.pc,8⟩, ⟨context s,8⟩]

def Granted (s : State) (event : Observation) : Prop :=
  (event.instruction.isSome → ∃ r ∈ codeRegions s.pc, Span r.base r.size event.pc 4) ∧
  (∀ a width, (a,width) ∈ event.reads →
    (∃ r ∈ readRegions s, Span r.base r.size a width) ∧ s.mem.canRead a width = true) ∧
  (∀ a width, (a,width) ∈ event.writes →
    (∃ r ∈ writeRegions s, Span r.base r.size a width) ∧ s.mem.canWrite a width = true)

def finds (event : Observation) : Option Address :=
  match event.operation with
  | some (.close fd) => some fd
  | _ => none

def nativeTable (table : DescriptorTable) (events : List Observation) : DescriptorTable :=
  (events.filterMap finds).foldl (fun current fd p => if p = fd then none else current p) table

def PeerByte (s : State) (a : Address) : Prop :=
  (∀ r ∈ codeRegions s.pc ++ readRegions s, ¬ Within r.base r.size a) ∧
  ¬ Within (context s) 64 a ∧ ¬ Within (continuation s) 4 a ∧ s.mem.canWrite a 1 = true

def patch (s : State) (a : Address) (byte : BitVec 8) : State := s.setMem (s.mem.write8 a byte)

def Delivered (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (events : List Observation) : Prop :=
  match owned with
  | none => events.filterMap finds = [] ∧ pending .idle = none ∧ contextBorrow .idle = []
  | some socket =>
    events.filterMap finds = [socket.fd] ∧
    Close .idle table (.issued socket) table ∧
    Close (.issued socket) table (.detached socket) (nativeTable table events) ∧
    Close (.detached socket) (nativeTable table events) (.returned socket c) (nativeTable table events) ∧
    pending (.returned socket c) = none ∧ (∀ stage, contextBorrow stage = [])

def PeerDescriptorOrder (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (before : List Observation) (fd : Address) (value : Option Nat) : Prop :=
  match owned with
  | none => nativeTable (replace table fd value) before = replace (nativeTable table before) fd value
  | some socket =>
    if (before.filterMap finds).isEmpty then
      (peerMayReplace (.issued socket) fd value →
        Owns (replace table fd value) (some socket) ∧
        release (replace table fd value) socket = replace (release table socket) fd value)
    else
      (peerMayReplace (.detached socket) fd value →
        Close (.detached socket) (replace (nativeTable table before) fd value)
          (.returned socket c) (replace (nativeTable table before) fd value) ∧
        (fd = socket.fd → replace (nativeTable table before) fd value socket.fd = value))

def SamePublic (loader other : Loader) (s u : State) : Prop :=
  loader = other ∧ s.pc = u.pc ∧ s.sp = u.sp ∧ context s = context u ∧ continuation s = continuation u ∧
  s.mem.read64 (context s) = u.mem.read64 (context u)

def requirements : Requirements where
  image := image
  reference := ∀ loader owned table regs c s t events, Entry loader owned table s →
    Returned s.pc (continuation s) loader regs c s events t →
    let result := reference table owned
    t.readReg64 .x0 = result.status ∧ t.mem.read64 (context s) = result.slot ∧ nativeTable table events = result.table
  abi := ∀ loader owned table regs c s t events, Entry loader owned table s →
    Returned s.pc (continuation s) loader regs c s events t → ABI s t
  memorySafety := ∀ loader owned table regs c s t events, Entry loader owned table s →
    Returned s.pc (continuation s) loader regs c s events t →
    (∀ event ∈ events, Granted s event) ∧
    (∀ a, (∀ r ∈ writeRegions s, ¬ Within r.base r.size a) → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ loader owned table regs c s, Entry loader owned table s →
    ∃ t events, Returned s.pc (continuation s) loader regs c s events t ∧ events.length ≤ 31 ∧
      ∀ u other, Returned s.pc (continuation s) loader regs c s other u → u = t ∧ other = events
  concurrency := ∀ loader owned table regs c s mid t before after, Entry loader owned table s →
    Prefix s.pc (continuation s) loader regs c s before mid →
    Returned s.pc (continuation s) loader regs c mid after t →
    (∀ a byte, PeerByte s a →
      Prefix s.pc (continuation s) loader regs c (patch s a byte) before (patch mid a byte) ∧
      Returned s.pc (continuation s) loader regs c (patch mid a byte) after (patch t a byte)) ∧
    (∀ fd value, PeerDescriptorOrder owned table c before fd value)
  publicTrace := ∀ loader nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry loader owned table s → Entry nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.pc (continuation s) loader regs c s events t →
    Returned u.pc (continuation u) nextLoader otherRegs d u observed v → events = observed
  disclosure := ∀ loader nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry loader owned table s → Entry nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.pc (continuation s) loader regs c s events t →
    Returned u.pc (continuation u) nextLoader otherRegs d u observed v → t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ (cost : Observation → Nat) loader nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry loader owned table s → Entry nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.pc (continuation s) loader regs c s events t →
    Returned u.pc (continuation u) nextLoader otherRegs d u observed v →
    (events.map cost).sum = (observed.map cost).sum
  effects := ∀ loader owned table regs c s t events, Entry loader owned table s →
    Returned s.pc (continuation s) loader regs c s events t →
    Delivered owned table c events ∧ (∀ stage, contextBorrow stage = []) ∧
    t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

end Discv5.ShellClose.ARM64.MacOS
