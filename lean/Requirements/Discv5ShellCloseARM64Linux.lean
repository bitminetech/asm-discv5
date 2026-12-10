import Models.Discv5ShellCloseARM64LinuxImage
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellCloseLinux

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ShellSockaddr.ARM64 (Span Within)

def continuation (s : State) : Address := s.readReg64 .lr
def context (s : State) : Address := s.readReg64 .x0

/-- The Linux AArch64 raw close syscall is dispatched to the kernel close
implementation. Its entire userspace register effect is the result in x0.
No caller buffer is passed to the syscall. -/
def closeBoundary (response : Completion) (s : State) : State :=
  if s.readReg64 (.gpr 8) = 57#64 then
    (s.writeReg64 .x0 response.status).advancePC
  else s.setStatus (.Exception "invalid close boundary")

def program (base : Address) (response : Completion) : Program :=
  Program.ofWords base words [] (closeBoundary response)

structure Entry (owned : Option Socket) (table : DescriptorTable) (s : State) : Prop where
  imageLoaded : ImageLoaded s.pc s.mem
  running : s.status = .Running
  codeValid : Region.Valid ⟨s.pc, 40⟩
  contextValid : Region.Valid ⟨context s, 64⟩
  contextAligned : (context s).toNat % 8 = 0
  contextRead : s.mem.canRead (context s) 64 = true
  contextWrite : s.mem.canWrite (context s) 64 = true
  socketRead : s.mem.canRead (context s) 8 = true
  socketWrite : s.mem.canWrite (context s) 8 = true
  descriptor : s.mem.read64 (context s) = slot owned
  owns : Owns table owned
  stackAligned : s.sp.toNat % 16 = 0
  codeApart : ∀ a, Within s.pc 40 a → ¬ Within (context s) 64 a
  returnOutside : ¬ Within s.pc 40 (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true

structure Call where
  number : Address
  descriptor : Address
  deriving DecidableEq

structure Observation where
  pc : Address
  instruction : Instr
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  call : Option Call
  deriving DecidableEq

def observe (ins : Instr) (s : State) : Observation :=
  match ins with
  | .ldr .W64 .X64 false _ mode => ⟨s.pc, ins, some ((evalAddrMode s mode).1, 8), none, none⟩
  | .str .X64 _ mode => ⟨s.pc, ins, none, some ((evalAddrMode s mode).1, 8), none⟩
  | .system false 0 => ⟨s.pc, ins, none, none, some ⟨s.readReg64 (.gpr 8), s.readReg64 .x0⟩⟩
  | _ => ⟨s.pc, ins, none, none, none⟩

inductive Returned (base stop : Address) (c : Completion) : State → List Observation → State → Prop
  | done {s : State} (atReturn : s.pc = stop) : Returned base stop c s [] s
  | next {s t : State} {ins : Instr} {tail : List Observation}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program base c).fetchMem s.mem s.pc = some ins)
      (step : Returned base stop c ((program base c).evalInst ins s) tail t) :
      Returned base stop c s (observe ins s :: tail) t

/-- A fetched instruction prefix, where every executed instruction remains
strictly before the first transfer to the return address. -/
inductive Prefix (base stop : Address) (c : Completion) : State → List Observation → State → Prop
  | empty (s : State) : Prefix base stop c s [] s
  | next {s t : State} {ins : Instr} {tail : List Observation}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program base c).fetchMem s.mem s.pc = some ins)
      (step : Prefix base stop c ((program base c).evalInst ins s) tail t) :
      Prefix base stop c s (observe ins s :: tail) t

def Granted (s : State) (owned : Option Socket) (table : DescriptorTable) (event : Observation) : Prop :=
  Span s.pc 40 event.pc 4 ∧ s.mem.canExec event.pc 4 = true ∧
  (∀ a width, event.read = some (a, width) →
    Span (context s) 8 a width ∧ s.mem.canRead a width = true) ∧
  (∀ a width, event.write = some (a, width) →
    Span (context s) 8 a width ∧ s.mem.canWrite a width = true) ∧
  (∀ call, event.call = some call → call.number = 57#64 ∧ ∃ socket,
    owned = some socket ∧ call.descriptor = socket.fd ∧ table socket.fd = some socket.identity)

def ABI (s t : State) : Prop :=
  t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ∀ r : BitVec 5, r ≠ 0 → r ≠ 8 → r ≠ 9 → r ≠ 10 → t.regs.read r = s.regs.read r

def SamePublic (s u : State) : Prop :=
  s.pc = u.pc ∧ context s = context u ∧ continuation s = continuation u ∧
  s.mem.read64 (context s) = u.mem.read64 (context u)

def nativeTable (table : DescriptorTable) (events : List Observation) : DescriptorTable :=
  (events.filterMap Observation.call).foldl (fun current call fd =>
    if call.number = 57#64 ∧ fd = call.descriptor then none else current fd) table

/-- A peer writes a separately owned byte, disjoint from the context,
instruction image and the caller's return instruction. -/
def PeerByte (s : State) (a : Address) : Prop :=
  ¬ Within s.pc 40 a ∧ ¬ Within (context s) 64 a ∧
  ¬ Within (continuation s) 4 a ∧ s.mem.canWrite a 1 = true

def patch (s : State) (a : Address) (byte : BitVec 8) : State := s.setMem (s.mem.write8 a byte)

def Delivered (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (events : List Observation) : Prop :=
  match owned with
  | none => events.filterMap Observation.call = [] ∧
    pendingOperation .idle = none ∧ pendingContextAccesses .idle = []
  | some socket =>
    events.filterMap Observation.call = [⟨57, socket.fd⟩] ∧
    NativeClose .idle table (.issued socket) table ∧
    NativeClose (.issued socket) table (.detached socket) (nativeTable table events) ∧
    NativeClose (.detached socket) (nativeTable table events) (.completed socket c) (nativeTable table events) ∧
    pendingOperation (.completed socket c) = none ∧
    (∀ stage : Progress, pendingContextAccesses stage = [])

def PeerDescriptorOrder (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (before : List Observation) (fd : Address) (value : Option Nat) : Prop :=
  match owned with
  | none => nativeTable (replace table fd value) before = replace (nativeTable table before) fd value
  | some socket =>
    if (before.filterMap Observation.call).isEmpty then
      (PeerMayReplace (.issued socket) fd value →
        Owns (replace table fd value) (some socket) ∧
        release (replace table fd value) socket = replace (release table socket) fd value)
    else
      (PeerMayReplace (.detached socket) fd value →
        NativeClose (.detached socket) (replace (nativeTable table before) fd value)
          (.completed socket c) (replace (nativeTable table before) fd value) ∧
        (fd = socket.fd → replace (nativeTable table before) fd value socket.fd = value))

def effects (owned : Option Socket) (table : DescriptorTable)
    (s t : State) (events : List Observation) : Prop :=
  {t with pc := 0, regs := RegFile.empty, pstate := s.pstate, mem := Memory.empty} =
    {s with pc := 0, regs := RegFile.empty, mem := Memory.empty} ∧
  events.filterMap Observation.call = (owned.toList.map fun socket => ⟨57, socket.fd⟩) ∧
  nativeTable table events = (reference table (next owned)).table

def requirements : Requirements where
  image := image
  reference := ∀ owned table c s t events, Entry owned table s →
    Returned s.pc (continuation s) c s events t →
    let result := reference table (next owned)
    t.readReg64 .x0 = result.status ∧ t.mem.read64 (context s) = result.slot ∧
      nativeTable table events = result.table
  abi := ∀ owned table c s t events, Entry owned table s →
    Returned s.pc (continuation s) c s events t → ABI s t
  memorySafety := ∀ owned table c s t events, Entry owned table s →
    Returned s.pc (continuation s) c s events t →
    (∀ event ∈ events, Granted s owned table event) ∧
      (∀ a, ¬ Within (context s) 8 a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ owned table c s, Entry owned table s →
    ∃ t events, Returned s.pc (continuation s) c s events t ∧ events.length ≤ 10 ∧
      ∀ u other, Returned s.pc (continuation s) c s other u → u = t ∧ other = events
  concurrency := ∀ owned table c s mid t before after, Entry owned table s →
    Prefix s.pc (continuation s) c s before mid →
    Returned s.pc (continuation s) c mid after t →
    (∀ a byte, PeerByte s a →
      Prefix s.pc (continuation s) c (patch s a byte) before (patch mid a byte) ∧
      Returned s.pc (continuation s) c (patch mid a byte) after (patch t a byte)) ∧
    (∀ fd value, PeerDescriptorOrder owned table c before fd value)
  publicTrace := ∀ owned other table peerTable c d s u t v events trace,
    Entry owned table s → Entry other peerTable u → SamePublic s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u trace v →
      events = trace
  disclosure := ∀ owned other table peerTable c d s u t v events trace,
    Entry owned table s → Entry other peerTable u → SamePublic s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u trace v →
      t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ (cost : Observation → Nat) owned other table peerTable c d s u t v events trace,
    Entry owned table s → Entry other peerTable u → SamePublic s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u trace v →
      (events.map cost).sum = (trace.map cost).sum
  effects := ∀ owned table c s t events, Entry owned table s →
    Returned s.pc (continuation s) c s events t → effects owned table s t events ∧ Delivered owned table c events

end Discv5.ShellClose.ARM64.Linux
