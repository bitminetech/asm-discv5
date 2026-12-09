import Models.Discv5EntrySetRISCV64Native

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

def returnCode : Outcome → Address
  | .full => 1#64
  | _ => 0#64

def Result (p : Placement) (s t : Machine) : Prop :=
  let (outcome, updated) := update (oldEntries p s) (input p s)
  t.regs.get? .x10 = some (returnCode outcome) ∧
  mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 updated.length ∧
  (entries p s t updated.length).map Discv5.EntrySet.Entry.enrPair =
    updated.map Discv5.EntrySet.Entry.enrPair ∧
  (∀ slot < capacity, ∀ off < slotSize,
    slotByte p s t slot off = outputByte outcome (input p s) (slotByte p s s) (count p s) slot off)

def OwnsWrite (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ a, Writable s a ∧ p.physical a = phys

def OutsideWrites (p : Placement) (s t : Machine) : Prop :=
  ∀ phys, ¬OwnsWrite p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?

def FailureWrite (s : Machine) (e : Access) : Prop :=
  ∀ a n, e.write = some (a,n) → ∀ i < n, (stack s).Contains (a + BitVec.ofNat 64 i)

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  (∀ g ∈ e.fetches, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    Text base a ∧ p.executable a ∧ p.ordinary (p.physical a)) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Readable s b ∧ p.readable b ∧ p.ordinary (p.physical b)) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Writable s b ∧ p.writable b ∧ p.ordinary (p.physical b))

def Protected (s : Machine) (base a : Address) : Prop := Text base a ∨ Readable s a ∨ Writable s a

def Agreement (p q : Placement) (s t : Machine) (base : Address) : Prop :=
  ∀ a, Protected s base a → (view p s).byteAt a = (view q t).byteAt a

structure SamePublic (p q : Placement) (s t : Machine) : Prop where
  link : link s = link t
  stack : stackPointer s = stackPointer t
  state : stateAddress s = stateAddress t
  keyLoan : keyLoan s = keyLoan t
  valueLoan : valueLoan s = valueLoan t
  key : (input p s).key = (input q t).key
  keys : (oldEntries p s).map Discv5.EntrySet.Entry.key = (oldEntries q t).map Discv5.EntrySet.Entry.key

def Footprint (trace : List Access) (a : Address) : Prop :=
  ∃ e ∈ trace,
    (∃ g ∈ e.fetches, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.read = some (addr,n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.write = some (addr,n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i)

def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def requirements : Requirements where
  image := image
  reference := (∀ p s base t trace, Entry p s base → Completed base s t trace → Result p s t) ∧
    ∀ p s base t trace, Entry p s base → Completed base s t trace → t.regs.get? .x10 = some 1 →
      (∀ a, (table s).Contains a → (view p t).byteAt a = (view p s).byteAt a) ∧
      ∀ e ∈ trace, FailureWrite s e
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    ∀ i < 13, savedGpr t i = savedGpr s i
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    (∀ e ∈ trace, Granted p s base e) ∧ RAMFrame p.ordinary s t ∧ OutsideWrites p s t
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 14504 ∧ NativeRun (link s) s trace.length t ∧
    (∀ n u, NativeRun (link s) s n u → ∃ k, NativeRun (link s) u k t ∧ n+k=trace.length) ∧
    (∀ n u, NativeRun (link s) s n u → n < trace.length → ∃ v, NativeStep u v) ∧
    (∀ u other, Completed base s u other → u = t ∧ other = trace)
  concurrency :=
    (∀ p s base t trace, Entry p s base → Completed base s t trace → ∀ phys,
      (∃ a, Footprint trace a ∧ p.physical a = phys) →
      ∃ a, Protected s base a ∧ p.physical a = phys) ∧
    ∀ p q s t base u trace, Entry p s base → Entry q t base → SamePublic p q s t →
      Agreement p q s t base → Completed base s u trace →
      ∃ v, Completed base t v trace ∧ Result q t v ∧ OutsideWrites q t v
  publicTrace := ∀ p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
    Completed base s u a → Completed base t v b → a = b
  disclosure := ∀ p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
    Completed base s u a → Completed base t v b → a = b ∧ u.regs.get? .x10 = v.regs.get? .x10
  timing := ∀ latency p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
    Completed base s u a → Completed base t v b → cost latency a = cost latency b
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace → Kept s t ∧ OutsideWrites p s t

end Discv5.EntrySet.RISCV64
