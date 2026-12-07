import Models.Discv5ReqidOutRISCV64Boundary

noncomputable section

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def Granted (p : Placement) (s : Machine) (base : Address) (event : Access) : Prop :=
  (∀ f ∈ event.granules, (f.2 = 2 ∨ f.2 = 4) ∧ ∀ i < f.2,
    InputCode base (f.1 + BitVec.ofNat 64 i) ∧ p.executable (f.1 + BitVec.ofNat 64 i)) ∧
  (∀ a width, event.read = some (a, width) → ∀ i < width,
    let addr := a + BitVec.ofNat 64 i
    (InputData p s addr ∨ (stack s).Contains addr) ∧ p.readable addr) ∧
  (∀ a width, event.write = some (a, width) → ∀ i < width,
    let addr := a + BitVec.ofNat 64 i
    ((output p s).Contains addr ∨ (stack s).Contains addr) ∧ p.writable addr ∧ p.ordinary (p.physical addr))

def PhysicalOutputOrStack (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, ((output p s).Contains a ∨ (stack s).Contains a) ∧ p.physical a = physical

/-- The Linux U-mode calling boundary protects the physical backing for code, data,
stack and output. Independent peers can use ordinary RAM outside those grants
while page tables and other translation metadata remain stable. -/
def Independent (p : Placement) (s : Machine) (base physical : Address) : Prop :=
  p.ordinary physical ∧
    ∀ a, InputCode base a ∨ InputData p s a ∨ (stack s).Contains a ∨ (output p s).Contains a →
      p.physical a ≠ physical

/-- The parsed identifier and its length appear in the canonical output. The caller's
scratch, stack and continuation are public addresses. Private registers, previous output
and stack data do not become public and the caller controls scheduling and later use. -/
structure PublicEq (p : Placement) (a b : Machine) : Prop where
  sp : stackPointer a = stackPointer b
  scratch : RISCV64.scratch a = RISCV64.scratch b
  link : Discv5.LogDistance.RISCV64.link a = Discv5.LogDistance.RISCV64.link b
  length : RISCV64.length p a = RISCV64.length p b
  bytes : identifier p a = identifier p b

/-- Public latency costs depend on the observed granules and address events.
The target requires ordinary RAM and public mapping and scheduling context,
with deployment evidence for the selected Sail instruction forms and memory. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := image
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .x10 = some (endPointer (destination s) (identifier p s)) ∧
    ∀ i < (encoded p s).length,
      (view p t).byteAt (destination s + BitVec.ofNat 64 i) = (encoded p s)[i]!
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    (∀ event ∈ trace, Granted p s base event) ∧ RAMFrame p.ordinary s t ∧
    ∀ physical, ¬PhysicalOutputOrStack p s physical →
      t.mem[physical.toNat]? = s.mem[physical.toNat]?
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 115 + 7 * (length p s).toNat ∧
    ∀ t' obs, Completed base s t' obs → t' = t ∧ obs = trace
  concurrency := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    ∀ peer, Independent p s base peer →
    (∀ ev ∈ trace, (∀ f ∈ ev.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.read = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer) ∧
      (∀ a width, ev.write = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer)) ∧
    t.mem[peer.toNat]? = s.mem[peer.toNat]?
  publicTrace := ∀ p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq p a b →
    Completed base a af ta → Completed base b bf tb → ta = tb
  disclosure := ∀ p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq p a b →
    Completed base a af ta → Completed base b bf tb →
    af.regs.get? .x10 = bf.regs.get? .x10 ∧
      ∀ i < (encoded p a).length, (view p af).byteAt (destination a + BitVec.ofNat 64 i) =
        (view p bf).byteAt (destination b + BitVec.ofNat 64 i)
  timing := ∀ cost p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq p a b →
    Completed base a af ta → Completed base b bf tb → time cost ta = time cost tb
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState

end Discv5.ReqidOut.RISCV64
