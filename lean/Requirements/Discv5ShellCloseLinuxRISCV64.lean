import Models.Discv5ShellCloseLinuxRISCV64Replay

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

def Peer (place : Placement) (s : Machine) (a : Address) : Prop :=
  place.ordinary a ∧
  (∀ v, (code (pc s)).Contains v → place.backing v ≠ a) ∧
  (∀ v, (context (input s)).Contains v → place.backing v ≠ a) ∧
  place.backing (link s) ≠ a

def patch (s : Machine) (a : Address) (byte : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat byte}

def Granted (place : Placement) (s : Machine) (owned : Option Socket) (table : DescriptorTable)
    (e : Observation) : Prop :=
  (∀ (a : Address) (n : Nat), (a,n) ∈ e.fetches → Span (code (pc s)) a n ∧
    ∀ i < n, place.executable.executable (a + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.read = some (a,n) → Span (socketRegion (input s)) a n ∧
    ∀ i < n, place.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.write = some (a,n) → Span (socketRegion (input s)) a n ∧
    ∀ i < n, place.writable (a + BitVec.ofNat 64 i)) ∧
  (∀ call, e.call = some call → call.number = 57#64 ∧ ∃ socket,
    owned = some socket ∧ call.descriptor = socket.fd ∧ table socket.fd = some socket.identity)

def Preserved (s t : Machine) : Prop :=
  t.regs.get? .PC = some (link s) ∧ sp t = sp s ∧ Kept s t

def PublicEq (place peer : Placement) (s t : Machine) : Prop :=
  pc s = pc t ∧ input s = input t ∧ link s = link t ∧
    found place s (input s) = found peer t (input t)

def nativeTable (table : DescriptorTable) (events : List Observation) : DescriptorTable :=
  (events.filterMap Observation.call).foldl (fun current call fd =>
    if call.number = 57#64 ∧ fd = call.descriptor then none else current fd) table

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

def Effects (owned : Option Socket) (table : DescriptorTable)
    (s t : Machine) (events : List Observation) : Prop :=
  events.filterMap Observation.call = owned.toList.map (fun socket => ⟨57, socket.fd⟩) ∧
  nativeTable table events = (reference table (next owned)).table ∧ Kept s t

def requirements : Requirements where
  image := image
  reference := ∀ place owned table c s t events, Entry place owned table s → Finished c s t events →
    let spec := reference table (next owned)
    t.regs.get? .x10 = some spec.status ∧ found place t (input s) = spec.slot ∧
      nativeTable table events = spec.table
  abi := ∀ place owned table c s t events, Entry place owned table s → Finished c s t events → Preserved s t
  memorySafety := ∀ place owned table c s t events, Entry place owned table s → Finished c s t events →
    (∀ e ∈ events, Granted place s owned table e) ∧
      (∀ a, ¬OwnedByte place s a → t.mem[a.toNat]? = s.mem[a.toNat]?)
  termination := ∀ place owned table c s, Entry place owned table s → ∃ t events, Finished c s t events ∧
    events.length ≤ 9 ∧ (∀ u other, Finished c s u other → u = t ∧ other = events) ∧
    ∀ mid steps, Replay c (pc s) (link s) s steps mid → steps.length ≤ 9
  concurrency := ∀ place owned table c s mid t before after, Entry place owned table s →
    Replay c (pc s) (link s) s before mid → Replay c (pc s) (link s) mid after t →
    t.regs.get? .PC = some (link s) →
    (∀ a byte, Peer place s a →
      Replay c (pc s) (link s) (patch s a byte) before (patch mid a byte) ∧
      Replay c (pc s) (link s) (patch mid a byte) after (patch t a byte)) ∧
    (∀ fd value, PeerDescriptorOrder owned table c before fd value)
  publicTrace := ∀ place peer owned other table otherTable c d s u t v events trace,
    Entry place owned table s → Entry peer other otherTable u → PublicEq place peer s u →
    Finished c s t events → Finished d u v trace → events = trace
  disclosure := ∀ place peer owned other table otherTable c d s u t v events trace,
    Entry place owned table s → Entry peer other otherTable u → PublicEq place peer s u →
    Finished c s t events → Finished d u v trace → t.regs.get? .x10 = v.regs.get? .x10
  timing := ∀ (cost : Observation → Nat) place peer owned other table otherTable c d s u t v events trace,
    Entry place owned table s → Entry peer other otherTable u → PublicEq place peer s u →
    Finished c s t events → Finished d u v trace → (events.map cost).sum = (trace.map cost).sum
  effects := ∀ place owned table c s t events, Entry place owned table s → Finished c s t events →
    Effects owned table s t events ∧ Delivered owned table c events

end Discv5.ShellClose.LinuxRISCV64
