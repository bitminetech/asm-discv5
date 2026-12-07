import Models.Discv5MsgFinishRISCV64Boundary

noncomputable section

namespace Discv5.MsgFinish.RISCV64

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
    ((input s).Contains addr ∨ (stack s).Contains addr) ∧ p.readable addr) ∧
  (∀ a width, event.write = some (a, width) → ∀ i < width,
    let addr := a + BitVec.ofNat 64 i
    ((output s).Contains addr ∨ (stack s).Contains addr) ∧ p.writable addr ∧ p.ordinary (p.physical addr))

def PhysicalOutputOrStack (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, ((stack s).Contains a ∨ (output s).Contains a) ∧ physical = p.physical a

/-- The Linux U-mode calling boundary protects the physical backing for code, data,
stack and output. Independent peers can use ordinary RAM outside those grants
while page tables and other translation metadata remain stable. -/
def Independent (p : Placement) (s : Machine) (base physical : Address) : Prop :=
  p.ordinary physical ∧
    ∀ a, InputCode base a ∨ (input s).Contains a ∨ (stack s).Contains a ∨ (output s).Contains a →
      p.physical a ≠ physical

/-- The wrapper's trace reveals buffer layout, length and the caller continuation.
Its output additionally discloses the low type byte and the supplied payload bytes. -/
structure PublicEq (a b : Machine) : Prop where
  sp : stackPointer a = stackPointer b
  scratch : RISCV64.scratch a = RISCV64.scratch b
  link : Discv5.LogDistance.RISCV64.link a = Discv5.LogDistance.RISCV64.link b
  length : RISCV64.length a = RISCV64.length b

def PeerWrites (p : Placement) (s : Machine) (base : Address) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, Independent p s base w.1

def applyWrites (s : Machine) (bytes : List (Address × BitVec 8)) : Machine :=
  bytes.foldl (fun m w => StoreBE.RISCV64.patchRAM m w.1 w.2) s

/-- Public latency costs depend on the observed granules and address events.
The target requires ordinary RAM and public mapping and scheduling context,
with deployment evidence for the selected Sail instruction forms and memory. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := image
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    Copy.RISCV64.inputBytes (layout p) t (output s).size (destination s) = encoded p s
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    (∀ event ∈ trace, Granted p s base event) ∧ RAMFrame p.ordinary s t ∧
    ∀ physical, ¬PhysicalOutputOrStack p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 9200 ∧ (∀ u obs, Completed base s u obs → u = t ∧ obs = trace) ∧
    (∀ u obs, Replay base (link s) s obs u → obs.length ≤ trace.length)
  concurrency :=
    (∀ p s base t trace, Entry p s base → Completed base s t trace →
      ∀ peer, Independent p s base peer →
      (∀ ev ∈ trace, (∀ f ∈ ev.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ peer) ∧
        (∀ a width, ev.read = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer) ∧
        (∀ a width, ev.write = some (a, width) → ∀ i < width, p.physical (a + BitVec.ofNat 64 i) ≠ peer)) ∧
      t.mem[peer.toNat]? = s.mem[peer.toNat]?) ∧
    (∀ p s base t trace vs, Entry p s base → Completed base s t trace → PeerWrites p s base vs →
      Entry p (applyWrites s vs) base →
      ∃ u, Completed base (applyWrites s vs) u trace ∧
        Copy.RISCV64.inputBytes (layout p) t (output s).size (destination s) =
          Copy.RISCV64.inputBytes (layout p) u (output s).size (destination s) ∧
        (∀ physical, ¬PhysicalOutputOrStack p s physical → u.mem[physical.toNat]? = (applyWrites s vs).mem[physical.toNat]?))
  publicTrace := ∀ p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq a b →
    Completed base a af ta → Completed base b bf tb → ta = tb
  disclosure := ∀ p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq a b →
    (kind a).truncate 8 = (kind b).truncate 8 → payload p a = payload p b →
    Completed base a af ta → Completed base b bf tb →
      Copy.RISCV64.inputBytes (layout p) af (output a).size (destination a) =
        Copy.RISCV64.inputBytes (layout p) bf (output b).size (destination b)
  timing := ∀ cost p base a b af bf ta tb, Entry p a base → Entry p b base → PublicEq a b →
    Completed base a af ta → Completed base b bf tb → time cost ta = time cost tb
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.choiceState = s.choiceState ∧
    t.regs.get? .cur_privilege = s.regs.get? .cur_privilege

end Discv5.MsgFinish.RISCV64
