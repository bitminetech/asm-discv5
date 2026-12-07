import Proofs.Discv5ActionRISCV64Execute

namespace Discv5.Action.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access view stack stackPointer savedGpr)

inductive Transcript where
  | rejected (body : List Access)
  | appended (prelude : List Access) (zero : List Discv5.Zero.RISCV64.Access) (suffix : List Access)

def Transcript.body : Transcript → List Access
  | .rejected body => body
  | .appended before _ after => before ++ after

def Transcript.child : Transcript → List Discv5.Zero.RISCV64.Access
  | .rejected _ => []
  | .appended _ trace _ => trace

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.child.length

inductive Completed (base : Address) (s : Machine) : Machine → Transcript → Prop where
  | rejected {t : Machine} {events : List Access} :
    Replay base (link s) s events t → t.regs.get? .PC = some (link s) → Completed base s t (.rejected events)
  | appended {u v t : Machine} {prelude suffix : List Access} {events : List Discv5.Zero.RISCV64.Access} :
    Replay base (link s) s prelude u → u.regs.get? .PC = some (target base) →
    Discv5.StoreBE.RISCV64.link u = resume base → Discv5.Zero.RISCV64.Completed (target base) u v events →
    Replay base (link s) v suffix t → t.regs.get? .PC = some (link s) →
    Completed base s t (.appended prelude events suffix)

def Protected (p : Placement) (base : Address) (s : Machine) (a : Address) : Prop :=
  TextLoan base a ∨ CanRead p s a

def OwnStack (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, (stack s).Contains a ∧ p.physical a = physical

def Published (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, ((Region.mk (countField p s) 8).Contains a ∨ (outputRegion p s).Contains a) ∧ p.physical a = physical

def Result (p : Placement) (s t : Machine) : Prop :=
  match reference (capacity p s) (used p s) (size s) (argKind s) with
  | none => t.regs.get? .x10 = some 0 ∧ ∀ a, ¬ OwnStack p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  | some action => t.regs.get? .x10 = some (output p s) ∧
      readWord p t (countField p s) = BitVec.ofNat 64 action.usedAfter ∧
      (∀ i < action.length, (view p t).byteAt (output p s + BitVec.ofNat 64 i) = action.byte i) ∧
      ∀ a, ¬ OwnStack p s a → ¬ Published p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def BodyGranted (p : Placement) (base : Address) (s : Machine) (event : Access) : Prop :=
  (callerCode base).Contains event.pc ∧
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, let a := fetch.1 + BitVec.ofNat 64 i
    (callerCode base).Contains a ∧ p.executable a) ∧
  (∀ a width, event.read = some (a, width) → ∀ i < width, let addr := a + BitVec.ofNat 64 i
    CanRead p s addr ∧ p.readable addr) ∧
  ∀ a width, event.write = some (a, width) → ∀ i < width, let addr := a + BitVec.ofNat 64 i
    CanWrite p s addr ∧ p.writable addr

def ChildGranted (p : Placement) (base : Address) (s : Machine) (event : Discv5.Zero.RISCV64.Access) : Prop :=
  (calleeCode base).Contains event.pc ∧
  (∀ fetch ∈ event.granules, ∀ i < fetch.2, let a := fetch.1 + BitVec.ofNat 64 i
    (calleeCode base).Contains a ∧ p.executable a) ∧
  ∀ a, event.write = some a → (bufferLoan p s).Contains a ∧ p.writable a

def SamePublic (p q : Placement) (s t : Machine) : Prop :=
  stackPointer s = stackPointer t ∧ link s = link t ∧ scratchField s = scratchField t ∧
  buffer p s = buffer q t ∧ capacity p s = capacity q t ∧ used p s = used q t ∧ size s = size t

def StableLoan (p q : Placement) (base : Address) (s t : Machine) : Prop :=
  ∀ a, Protected p base s a → (view p s).byteAt a = (view q t).byteAt a

def PhysicalFootprint (p : Placement) (trace : Transcript) (addr : Address) : Prop :=
  (∃ e ∈ trace.body, (∃ g ∈ e.granules, ∃ i < g.2, addr = p.physical (g.1 + BitVec.ofNat 64 i)) ∨
    ∃ a w, (e.read = some (a,w) ∨ e.write = some (a,w)) ∧ ∃ i < w, addr = p.physical (a + BitVec.ofNat 64 i)) ∨
  ∃ e ∈ trace.child, (∃ g ∈ e.granules, ∃ i < g.2, addr = p.physical (g.1 + BitVec.ofNat 64 i)) ∨
    ∃ a, e.write = some a ∧ addr = p.physical a

def cost (body : Access → Nat) (child : Discv5.Zero.RISCV64.Access → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.child.map child).sum

/-- Memory grants describe normal stable Linux RAM. The timing cost model prices
the public fetches and data accesses, under the platform's admitted execution
context. The action kind is published in the initialized output record. -/
def requirements : Requirements where
  image := image
  reference := ∀ p extent s base t trace, Entry p extent s base → Completed base s t trace → Result p s t
  abi := ∀ p extent s base t trace, Entry p extent s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety := ∀ p extent s base t trace, Entry p extent s base → Completed base s t trace →
    (∀ event ∈ trace.body, BodyGranted p base s event) ∧ (∀ event ∈ trace.child, ChildGranted p base s event) ∧
    RAMFrame p.ordinary s t
  termination := ∀ p extent s base, Entry p extent s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 51 + 5 * size s ∧ ∀ u other, Completed base s u other → u = t ∧ other = trace
  concurrency :=
    (∀ p extent s base t trace, Entry p extent s base → Completed base s t trace →
      ∀ a, PhysicalFootprint p trace a → ∃ v, Protected p base s v ∧ p.physical v = a) ∧
    ∀ p q e f s u base t trace, Entry p e s base → Entry q f u base → SamePublic p q s u →
      StableLoan p q base s u → argKind s = argKind u → Completed base s t trace →
      ∃ v, Completed base u v trace ∧ Result q u v
  publicTrace := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base →
    SamePublic p q s u → Completed base s t trace → Completed base u v other → trace = other
  disclosure := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base →
    SamePublic p q s u → Completed base s t trace → Completed base u v other →
    trace = other ∧ t.regs.get? .x10 = v.regs.get? .x10
  timing := ∀ body child p q e f s u base t v trace other, Entry p e s base → Entry q f u base →
    SamePublic p q s u → Completed base s t trace → Completed base u v other → cost body child trace = cost body child other
  effects := ∀ p extent s base t trace, Entry p extent s base → Completed base s t trace → Kept s t

end Discv5.Action.RISCV64
