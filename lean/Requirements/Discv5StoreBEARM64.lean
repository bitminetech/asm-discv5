import Models.Discv5StoreBEARM64
import Proofs.Baseline
import Reference.Discv5StoreBE

namespace Discv5.StoreBE.ARM64

open Arm64
open Discv5.Baseline

abbrev Addr := Address

def output (s : State) : Region :=
  ⟨s.readReg64 .x0, (s.readReg64 .x2).toNat⟩

def codeRegion (base : Addr) : Region := ⟨base, 28⟩

/-- The loader attests the executable image. The caller makes the output span
independently accessible, exclusive, and stable through first return, and
keeps the code resident. The architectural model represents grants by data
permissions and does not model concurrent page remapping. The caller supplies
the public, executable continuation in LR. -/
structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  atEntry : s.pc = base
  length : (output s).size ≤ 8
  imageFit : (codeRegion base).Valid
  outputFit : (output s).Valid
  writable : OutputGrant base (output s).base s.mem (output s).size
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  linkExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ¬(codeRegion base).Contains (s.readReg64 .lr)

/-- A native call stops at first arrival at the caller's continuation. -/
structure Call (base : Addr) (start finish : State) (steps : Nat) (trace : List Observation) : Prop where
  retires : Retires (program base) steps trace start finish
  returns : finish.pc = start.readReg64 .lr
  first : ∀ event ∈ trace, event.fetch ≠ start.readReg64 .lr

/-- The output location, size, entry stack, and continuation are public.
X1 and the prior contents of the output are unrestricted. The caller
keeps volatile registers private after return, particularly X1 and X4,
and observes only the output span and promised preserved state. -/
structure SamePublic (left right : State) : Prop where
  pointer : (output left).base = (output right).base
  length : (output left).size = (output right).size
  stack : left.sp = right.sp
  link : left.readReg64 .lr = right.readReg64 .lr

/-- The confidentiality policy declassifies exactly the input's low bytes. -/
def disclosed (s : State) : Nat :=
  (s.readReg64 .x1).toNat % 256 ^ (output s).size

/-- Disjoint foreign byte writes represent interference excluded from the
callee's owned span. The environment independently keeps instruction bytes
and execution permissions stable while the call is in flight. -/
def applyWrites (memory : Memory) (writes : List (Addr × BitVec 8)) : Memory :=
  writes.foldl (fun m change => m.write8 change.1 change.2) memory

/-- Explicit target timing model. For a fixed public context, a retired
instruction's charge may depend on its identity (determined by the loaded PC)
and public data address. Deployment must establish the lack of secret operand
and store-data timing channels for the chosen core and memory profile.
Generic A64 hardware conformance does not imply this timing model. No DIT
extension or DIT-enabled state is assumed. -/
def modeledTime (charge : Observation → Nat) (trace : List Observation) : Nat :=
  (trace.map charge).sum

/-- The leaf flag is computed from the actually fetched instruction. The
vocabulary permits scalar arithmetic, local branches, a byte store, and RET. -/
def LeafEffects (start finish : State) (trace : List Observation) : Prop :=
  (∀ event ∈ trace, event.leaf = true) ∧
  finish.trace = start.trace ∧ finish.oracleIdx = start.oracleIdx ∧
  finish.fs = start.fs ∧ finish.physMemAvail = start.physMemAvail ∧
  (∀ a, finish.mem.perm a = start.mem.perm a)

/-- Independently reviewable baseline for the exact ARM64 entry image. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ base s t steps trace, Entry base s → Call base s t steps trace →
    t.mem.readBytes (output s).base (output s).size =
      ethlibEncode (s.readReg64 .x1) (output s).size
  abi := ∀ base s t steps trace, Entry base s → Call base s t steps trace →
    keptState t = keptState s ∧ t.sp = s.sp ∧ t.pc = s.readReg64 .lr
  memorySafety := ∀ base s t steps trace, Entry base s → Call base s t steps trace →
    (∀ event ∈ trace, event.leaf = true ∧ event.granted = true ∧
      ∀ i, i < 4 → (codeRegion base).Contains (event.fetch + BitVec.ofNat 64 i)) ∧
    (∀ a ∈ trace.filterMap Observation.write, (output s).Contains a) ∧
    (∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a)
  termination := ∀ base s, Entry base s →
    (∃ t trace, Call base s t (5 * (output s).size + 3) trace ∧
      Arm64.StepsUntil (program base) (fun st => st.pc = s.readReg64 .lr) s t) ∧
    (∀ t, Arm64.StepsUntil (program base) (fun st => st.pc = s.readReg64 .lr) s t →
      t.pc = s.readReg64 .lr →
      (∃ trace, Call base s t (5 * (output s).size + 3) trace) ∧
      5 * (output s).size + 3 ≤ 43 ∧ t.status = .Running)
  concurrency := ∀ base s t steps trace, Entry base s → Call base s t steps trace →
    (∀ writes, (∀ w ∈ writes, ¬(output s).Contains w.1) →
      (applyWrites s.mem writes).writeBytes (output s).base (encode (s.readReg64 .x1) (output s).size) =
        applyWrites t.mem writes) ∧
    (∀ mid preLength postLength pre post,
      Retires (program base) preLength pre s mid →
      Retires (program base) postLength post mid t →
      trace = pre ++ post →
      ∀ a b, ¬(codeRegion base).Contains a → ¬(output s).Contains a →
        Retires (program base) postLength post
          (mid.setMem (mid.mem.write8 a b)) (t.setMem (t.mem.write8 a b)))
  publicTrace := ∀ base a b a' b' ka kb left right, Entry base a → Entry base b →
    SamePublic a b → Call base a a' ka left → Call base b b' kb right →
    ka = kb ∧ left = right ∧ a'.pc = b'.pc
  disclosure := ∀ base a b a' b' ka kb left right, Entry base a → Entry base b →
    SamePublic a b → disclosed a = disclosed b →
    Call base a a' ka left → Call base b b' kb right →
    a'.mem.readBytes (output a).base (output a).size =
      b'.mem.readBytes (output b).base (output b).size
  timing := ∀ charge base a b a' b' ka kb left right, Entry base a → Entry base b →
    SamePublic a b → Call base a a' ka left → Call base b b' kb right →
    modeledTime charge left = modeledTime charge right
  effects := ∀ base s t steps trace, Entry base s → Call base s t steps trace →
    LeafEffects s t trace

end Discv5.StoreBE.ARM64
