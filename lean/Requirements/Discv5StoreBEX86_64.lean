import Models.Discv5StoreBEX86_64
import Proofs.Baseline
import Reference.Discv5StoreBE

namespace Discv5.StoreBE.X86_64

open X86
open Discv5.Baseline

def output (s : Cpu) : Region := ⟨s.regs.rdi, s.regs.rdx.toNat⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, 31⟩

/-- Trusted entry conditions for System V x86-64. The loader supplies the
complete live image. The caller attests that the output is a writable,
exclusive, stable ordinary-memory extent and that the existing return
slot is readable and protected from writes until return. Both regions
must fit the accessible address space. The pinned x86 model exposes total
memory and does not model ABI permission grants or concurrent remapping.
The native continuation and its layout are supplied by the caller. -/
structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  atEntry : s.rip = base
  length : (output s).size ≤ 8
  imageFit : (codeRegion base).Valid
  outputFit : (output s).Valid
  stackFit : (returnSlot s).Valid
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  footprint : Separation base s.regs.rsp s.regs.rdi (output s).size
  loopTarget : canonical (base + 8#64) = true
  exitTarget : canonical (base + 30#64) = true
  continuation : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ¬(codeRegion base).Contains (s.mem.readSize .q s.regs.rsp)

/-- The call boundary is first arrival at the pre-call return address. -/
structure Call (base : Val) (start finish : Cpu) (trace : List Observation) : Prop where
  retires : Retires base trace start finish
  returns : finish.rip = start.mem.readSize .q start.regs.rsp
  first : ∀ event ∈ trace, event.fetch ≠ start.mem.readSize .q start.regs.rsp

/-- X86 volatile registers may retain input data and remain private to the caller. -/
structure SamePublic (left right : Cpu) : Prop where
  pointer : (output left).base = (output right).base
  length : (output left).size = (output right).size
  stack : left.regs.rsp = right.regs.rsp
  link : left.mem.readSize .q left.regs.rsp = right.mem.readSize .q right.regs.rsp

def disclosed (s : Cpu) : Nat := s.regs.rsi.toNat % 256 ^ (output s).size

def outputBytes (m : Mem) (r : Region) : List (BitVec 8) :=
  (List.range r.size).map fun i => m.read (r.base + BitVec.ofNat 64 i)

def applyWrites (memory : Mem) (writes : List (Val × BitVec 8)) : Mem :=
  writes.foldl (fun m change => m.write change.1 change.2) memory

/-- Deployment must establish a target timing profile without a secret
register-operand or store-data timing channel for this instruction mix.
The model charges by the public fetch/data trace under a fixed public
execution context. This is a target timing assumption beyond generic
x86-64 architectural conformance. -/
def modeledTime (charge : Observation → Nat) (trace : List Observation) : Nat :=
  (trace.map charge).sum

/-- Independently reviewable baseline for the exact linked x86-64 image. -/
def requirements : Requirements where
  image := imageBytes
  reference := ∀ base s t trace, Entry base s → Call base s t trace →
    outputBytes t.mem (output s) = ethlibEncode s.regs.rsi (output s).size
  abi := ∀ base s t trace, Entry base s → Call base s t trace →
    keptRegs t.regs = keptRegs s.regs ∧ keptExtras t = keptExtras s ∧
    t.regs.rsp = s.regs.rsp + 8#64 ∧ t.rip = s.mem.readSize .q s.regs.rsp
  memorySafety := ∀ base s t trace, Entry base s → Call base s t trace →
    (∀ event ∈ trace, event.leaf = true ∧
      ∀ i, i < event.width → (codeRegion base).Contains (event.fetch + BitVec.ofNat 64 i)) ∧
    trace.filterMap Observation.read = [(s.regs.rsp, 8)] ∧
    (∀ a ∈ trace.filterMap Observation.write, (output s).Contains a) ∧
    (∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a)
  termination := ∀ base s, Entry base s →
    (∃ t trace, Call base s t trace ∧ trace.length = 8 * (output s).size + 4) ∧
    (∀ t trace, Call base s t trace →
      trace.length = 8 * (output s).size + 4 ∧ trace.length ≤ 68 ∧ t.ms = none)
  concurrency := ∀ base s t trace, Entry base s → Call base s t trace →
    (∀ patches, (∀ patch ∈ patches, ¬(output s).Contains patch.1) →
      ∀ a, (writeBytes (applyWrites s.mem patches) (output s).base (encode s.regs.rsi (output s).size)).read a =
        (applyWrites t.mem patches).read a) ∧
    (∀ mid before after, Retires base before s mid → Retires base after mid t →
      trace = before ++ after →
      ∀ a b, ¬(codeRegion base).Contains a → ¬(returnSlot s).Contains a → ¬(output s).Contains a →
        ∃ t', Retires base after { mid with mem := mid.mem.write a b } t' ∧ RelatedPatch t t' a b)
  publicTrace := ∀ base a b a' b' left right, Entry base a → Entry base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    left = right ∧ a'.rip = b'.rip
  disclosure := ∀ base a b a' b' left right, Entry base a → Entry base b →
    SamePublic a b → disclosed a = disclosed b →
    Call base a a' left → Call base b b' right →
    outputBytes a'.mem (output a) = outputBytes b'.mem (output b)
  timing := ∀ charge base a b a' b' left right, Entry base a → Entry base b →
    SamePublic a b → Call base a a' left → Call base b b' right →
    modeledTime charge left = modeledTime charge right
  effects := ∀ base s t trace, Entry base s → Call base s t trace →
    (∀ e ∈ trace, e.leaf = true) ∧ keptExtras t = keptExtras s ∧
    (∀ i, i < 8 → t.mem.read (s.regs.rsp + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rsp + BitVec.ofNat 64 i))

end Discv5.StoreBE.X86_64
