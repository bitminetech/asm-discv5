import Models.Discv5MsgFieldARM64

namespace Discv5.Requirements.MsgField.ARM64

open Arm64 Discv5.Baseline Discv5.Model.MsgField.ARM64 Discv5.Reference.MsgField

def argument (s : State) : Address := s.readReg64 (.gpr 1)
def link (s : State) : Address := s.readReg64 (.gpr 30)
def headerExtent (s : State) : Region := ⟨header s, headerSize⟩
def recordExtent (s : State) (layout : Layout) : Region :=
  ⟨tableBase s, recordSize * layout.records⟩
def codeExtent (s : State) : Region := ⟨s.pc, 72⟩

/-- A caller supplies a successfully decoded list in its scratch Items buffer.
The witness gives the immediate-child subtree spans of the preorder records.
It is independent of the requested index. It constrains the header, root and
each immediate-child count, while payload and descendant data may vary.
The ordinary RAM lease keeps this layout and executable bytes stable during
the call, and sibling readers may share it. -/
structure Entry (s : State) (layout : Layout) : Prop where
  loaded : ImageLoaded s.pc s.mem
  codeValid : (codeExtent s).Valid
  live : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (link s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (link s) 4 = true
  returnOutside : ∀ site : Fin 18, link s ≠ sitePC s.pc site
  scratchValid : (s.readReg64 (.gpr 0)).toNat + itemsOffset + headerSize + recordSize * capacity ≤ 2 ^ 64
  headerAligned : (header s).toNat % 8 = 0
  headerValid : (headerExtent s).Valid
  recordsValid : (recordExtent s layout).Valid
  layoutValid : layout.Valid
  offsetAtLeastHeader : headerSize ≤ (relativeRecords s).toNat
  offsetAligned : (relativeRecords s).toNat % 8 = 0
  dataFits : (relativeRecords s).toNat + recordSize * layout.records ≤ (s.mem.read64 (header s)).toNat
  availableSize : (s.mem.read64 (header s)).toNat ≤ headerSize + recordSize * capacity
  recordCount : s.mem.read64 (header s + 16#64) = BitVec.ofNat 64 layout.records
  rootIsList : s.mem.read64 (tableBase s) = 2#64
  rootCount : subtreeCount s.mem (tableBase s) 0 = BitVec.ofNat 64 layout.records
  childCounts : EncodedTail (subtreeCount s.mem (tableBase s)) 1 layout.childSpans
  headerRead : s.mem.canRead (header s + 8#64) 8 = true
  recordsRead : ∀ j < layout.records, s.mem.canRead (recordAddress (tableBase s) j + 24#64) 8 = true

def Completed (initial final : State) (trace : List Observation) : Prop :=
  Replay initial.pc initial trace final ∧ final.pc = link initial

inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State}
      (inside : s.pc ≠ link initial)
      (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) : NativePrefix initial (n + 1) s final

/-- Structural layout, requested index, bases and continuation are public for
this access. The branch and read schedule reveals the number of skipped
subtrees and their record offsets. Plaintext payload values and all other
record fields remain outside the observable footprint. The caller keeps
unspecified scratch registers and flags private. -/
def PublicEq (a b : State) (la lb : Layout) : Prop :=
  a.pc = b.pc ∧ header a = header b ∧ tableBase a = tableBase b ∧
    argument a = argument b ∧ link a = link b ∧ la = lb

def LeaseAgreement (a b : State) (la lb : Layout) : Prop := PublicEq a b la lb

def referenceResult (s : State) (layout : Layout) : Address :=
  result (tableBase s) layout (argument s)

def DisclosedEq (a b : State) (la lb : Layout) : Prop :=
  PublicEq a b la lb ∧ referenceResult a la = referenceResult b lb

def ReadAllowed (s : State) (layout : Layout) (read : Address × Nat) : Prop :=
  s.mem.canRead read.1 read.2 = true ∧ read.2 = 8 ∧
    ((∀ i < read.2, (headerExtent s).Contains (read.1 + BitVec.ofNat 64 i)) ∨
     (∀ i < read.2, (recordExtent s layout).Contains (read.1 + BitVec.ofNat 64 i)))

/-- Architectural costs are a function of public retired sites, load addresses
and widths. Physical timing also requires platform conformance for these
scalar operations and ordinary RAM, with the same public initial timing
environment. Speculation, asynchronous effects and hardware data sampling
are outside this timing model. -/
structure PublicTiming where
  retire : Address → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map (fun (address, width) => model.read address width)).getD 0).sum

def admitted : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr _) _) |
    .moveWide .W64 .MOVZ (.gpr _) _ 0 |
    .logicalShift .W64 .ORR (.gpr _) .xzr (.gpr _) .LSL 0 |
    .addSubShift .W64 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0 |
    .addSubShift .W64 .ADD (.gpr _) (.gpr _) (.gpr _) .LSL _ |
    .addSubImm .W64 .SUB (.gpr _) (.gpr _) 1 false |
    .cbz .W64 false (.gpr _) _ | .b _ | .bCond .CS _ | .ret (.gpr 30) => true
  | _ => false

def bound : Nat := 6 + capacity * 8 + 6

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Discv5.Model.MsgField.Image.arm64Words
  reference := ∀ s (children : List EthLib.Serialization.Rlp.Item) final trace, Entry s (Layout.ofChildren children) → Completed s final trace →
    final.readReg64 (.gpr 0) = ethlibAddress (tableBase s) (.list children) (argument s)
  abi := ∀ s layout final trace, Entry s layout → Completed s final trace →
    final.pc = link s ∧ Preserves s final ∧ final.sp = s.sp
  memorySafety := ∀ s layout, Entry s layout →
    (∀ n reached, NativePrefix s n s reached → Preserves s reached ∧ reached.status = .Running) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed s layout read) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i)))
  termination := ∀ s layout, Entry s layout →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ bound) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ bound)
  concurrency := ∀ a b la lb af bf x y, Entry a la → Entry b lb → LeaseAgreement a b la lb →
    Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ af.readReg64 (.gpr 0) = bf.readReg64 (.gpr 0)
  publicTrace := ∀ a b la lb af bf x y, Entry a la → Entry b lb → PublicEq a b la lb →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b la lb af bf x y, Entry a la → Entry b lb → DisclosedEq a b la lb →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.readReg64 (.gpr 0) = bf.readReg64 (.gpr 0)
  timing := (∀ site : Fin 18, admitted instructions[site.val]! = true) ∧
    ∀ model a b la lb af bf x y, Entry a la → Entry b lb → PublicEq a b la lb →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ s layout n reached, Entry s layout → NativePrefix s n s reached →
    reached.mem = s.mem ∧ reached.oracleIdx = s.oracleIdx ∧ reached.trace = s.trace

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.MsgField.ARM64
