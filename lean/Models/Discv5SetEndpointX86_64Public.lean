import Models.Discv5SetEndpointX86_64Native

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline

/-- Public pointers and existing keys; endpoint and table values remain private. -/
structure IPPublic (s u : Cpu) : Prop where
  pc : s.rip = u.rip
  sp : s.regs.rsp = u.regs.rsp
  statePointer : s.regs.rdi = u.regs.rdi
  endpointPointer : s.regs.rsi = u.regs.rsi
  keys : (Discv5.EntrySet.X86_64.oldEntries s).map Discv5.EntrySet.Entry.key =
    (Discv5.EntrySet.X86_64.oldEntries u).map Discv5.EntrySet.Entry.key

structure SamePublic (s u : Cpu) : Prop where
  inputs : IPPublic s u
  family : family s = family u
  port : port s = port u
  continuation : continuation s = continuation u

def publicCost (charge : Event → Nat) (events : List Event) : Nat := (events.map charge).sum

def PostFrame (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬(stack s).Contains a → ¬(table s).Contains a → m.read a = s.mem.read a


def keptABI (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15


def PeerOutside (initial : Cpu) (a : Val) : Prop :=
  ∀ region ∈ codeRegions initial ++ readRegions initial, ¬region.Contains a


def eventAccess : Event → Access
  | .caller e => e
  | .entrySet (.caller e) => ⟨e.fetch,e.width,e.read,e.write⟩
  | .entrySet (.copy e) => ⟨e.fetch,e.width,e.read,e.write.map (fun a => (a,1))⟩
  | .storeBE e => ⟨e.fetch,e.width,e.read,e.write.map (fun a => (a,1))⟩

def EventGranted (g : Grants) (initial : Cpu) (event : Event) : Prop :=
  let e := eventAccess event
  (∃ r ∈ codeRegions initial, ∀ k < e.width,
    r.Contains (e.fetch + BitVec.ofNat 64 k) ∧ canonical (e.fetch + BitVec.ofNat 64 k) = true ∧
      g.executable (e.fetch + BitVec.ofNat 64 k)) ∧
  (∀ p n, e.read = some (p,n) → ∃ r ∈ readRegions initial, ∀ k < n,
    r.Contains (p + BitVec.ofNat 64 k) ∧ canonical (p + BitVec.ofNat 64 k) = true ∧
      g.readable (p + BitVec.ofNat 64 k)) ∧
  (∀ p n, e.write = some (p,n) → ∃ r ∈ writeRegions initial, ∀ k < n,
    r.Contains (p + BitVec.ofNat 64 k) ∧ canonical (p + BitVec.ofNat 64 k) = true ∧
      g.writable (p + BitVec.ofNat 64 k))


def AllGranted (g : Grants) (initial : Cpu) (events : List Event) : Prop :=
  ∀ event ∈ events, EventGranted g initial event


def Touches (event : Event) (a : Val) : Prop :=
  let e := eventAccess event
  (∃ k, k < e.width ∧ e.fetch + BitVec.ofNat 64 k = a) ∨
  (∃ p n, e.read = some (p,n) ∧ ∃ k, k < n ∧ p + BitVec.ofNat 64 k = a) ∨
  (∃ p n, e.write = some (p,n) ∧ ∃ k, k < n ∧ p + BitVec.ofNat 64 k = a)

def Writes (event : Event) (a : Val) : Prop :=
  ∃ p n, (eventAccess event).write = some (p,n) ∧ ∃ k, k < n ∧ p + BitVec.ofNat 64 k = a

def Separate (s t : Cpu) : Prop :=
  (∀ r ∈ writeRegions s, ∀ q ∈ codeRegions t ++ readRegions t,
    ∀ a, ¬(r.Contains a ∧ q.Contains a)) ∧
  (∀ r ∈ codeRegions s ++ readRegions s, ∀ q ∈ writeRegions t,
    ∀ a, ¬(r.Contains a ∧ q.Contains a))


def nativeObservation (base : Val) (s : Cpu) : Option Access :=
  match fetch base s with
  | some i => some (eventAccess (.caller (observe s i)))
  | none => match Discv5.EntrySet.X86_64.fetch (entrySetTarget base) s with
    | some i => some (eventAccess (.entrySet (.caller (Discv5.EntrySet.X86_64.observe s i))))
    | none => match Discv5.Copy.X86_64.fetch (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base)) s with
      | some i => some (eventAccess (.entrySet (.copy (Discv5.Copy.X86_64.observe s i))))
      | none => (Discv5.StoreBE.X86_64.fetch (storeBETarget base) s).map
          (fun i => eventAccess (.storeBE (Discv5.StoreBE.X86_64.observe s i)))


inductive ObservedNativeRun (base stop : Val) : Cpu → List (Option Access) → Cpu → Prop where
  | done (s : Cpu) : ObservedNativeRun base stop s [] s
  | next {s t : Cpu} {trace : List (Option Access)} (i : Instr)
      (running : s.rip ≠ stop) (live : s.ms = none) (fetched : nativeFetch base s = some i)
      (rest : ObservedNativeRun base stop (step i s) trace t) :
      ObservedNativeRun base stop s (nativeObservation base s :: trace) t


def Result (initial final : Cpu) : Prop :=
  let expected := update (Discv5.EntrySet.X86_64.oldEntries initial) (requestedEntries initial)
  final.regs.rax = (if expected.1 then 1#64 else 0#64) ∧
  final.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) = BitVec.ofNat 64 expected.2.length ∧
  Discv5.EntrySet.X86_64.entries initial final.mem expected.2.length = expected.2 ∧
  PostFrame initial final.mem


end Discv5.SetEndpoint.X86_64
