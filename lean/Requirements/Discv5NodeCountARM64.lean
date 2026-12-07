import Models.Discv5NodeCountARM64

namespace Discv5.Requirements.NodeCount.ARM64

open Arm64 Discv5.Baseline Discv5.Model.NodeCount.ARM64 Discv5.Reference.NodeCount

def scratch (s : State) : Address := s.readReg64 (.gpr 0)
def bucket (s : State) : Address := s.readReg64 (.gpr 1)
def kind (s : State) : Address := s.readReg64 (.gpr 2)
def continuation (s : State) : Address := s.readReg64 (.gpr 30)

def scratchExtent (s : State) : Region := ⟨scratch s, 16⟩
def tableExtent (s : State) : Region := ⟨tableBase s, slots * slotSize⟩
def codeExtent (s : State) : Region := ⟨s.pc, 116⟩

/-- The routing-table access is read-only. The caller supplies ordinary
little-endian RAM and holds read leases on the scratch pointer field and
routing metadata for the call. Routing table writers must serialize with
these leases. Unrelated memory may vary. The table is embedded in the live
state allocation, and a slot address of zero is reserved for absence. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  codeValid : (codeExtent s).Valid
  live : s.status = .Running
  scratchValid : (scratchExtent s).Valid
  tableValid : (tableExtent s).Valid
  stateOffsetValid : (s.mem.read64 (scratch s + 8#64)).toNat + tableOffset < 2 ^ 64
  tableNonzero : tableBase s ≠ 0#64
  scratchRead : s.mem.canRead (scratch s + 8#64) 8 = true
  markerRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 104#64) 1 = true
  bucketRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 105#64) 1 = true
  addedRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 120#64) 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ site : Fin 29, continuation s ≠ sitePC s.pc site

abbrev ABIResult := Address × Address × Address

def returnValues (s : State) : ABIResult :=
  (s.readReg64 (.gpr 0), s.readReg64 (.gpr 1), s.readReg64 (.gpr 2))

def referenceResult (s : State) : ABIResult :=
  let table := tableBase s
  let r := count (slotAt s.mem table) (bucket s) (kind s)
  (BitVec.ofNat 64 r.count, resultAddress table r.free, resultAddress table r.oldest)

def Completed (s final : State) (trace : List Observation) : Prop :=
  Replay s.pc s trace final ∧ final.pc = continuation s

inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State}
      (inside : s.pc ≠ continuation initial)
      (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) : NativePrefix initial (n + 1) s final

/-- The routing metadata used for maintenance comprises the table pointer,
state marker, bucket and unsigned insertion timestamp for each slot. These
are admitted public inputs for this helper's architectural trace guarantee,
including the filters and relevant virtual addresses. Key material, packet
data, and all other fields may vary. Callers requiring these routing fields
to remain private need a different implementation. -/
def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ scratch a = scratch b ∧ tableBase a = tableBase b ∧
    bucket a = bucket b ∧ kind a = kind b ∧ continuation a = continuation b ∧
    ∀ i < slots, slotAt a.mem (tableBase a) i = slotAt b.mem (tableBase b) i

/-- With stable code, the comparable state of a peer execution is obtained
by keeping the pointer and routing fields fixed. This permits read-only
overlap or arbitrary changes outside that footprint. -/
def LeaseAgreement (a b : State) : Prop := PublicEq a b

/-- The three return registers are the count, first free slot address and
oldest matching slot address, with zero for absence. The caller protects
any unspecified volatile register values and flags. -/
def DisclosedEq (a b : State) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def ReadAllowed (s : State) (read : Address × Nat) : Prop :=
  s.mem.canRead read.1 read.2 = true ∧
    (read.2 = 1 ∨ read.2 = 8) ∧
    ((∀ i < read.2, (scratchExtent s).Contains (read.1 + BitVec.ofNat 64 i)) ∨
     (∀ i < read.2, (tableExtent s).Contains (read.1 + BitVec.ofNat 64 i)))

/-- This architectural timing model charges public instruction sites and
public RAM addresses and widths. Physical timing requires platform
conformance to that cost model for this instruction subset, including a
common public starting environment, public branch and address effects, and
operand-independent costs for the fixed-form loads and scalar operations.
Speculation, hardware sampling, asynchronous effects and peer-dependent
contention are outside the observation model. -/
structure PublicTiming where
  retire : Address → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map (fun (address, width) => model.read address width)).getD 0).sum

def admitted : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr _) _) |
    .ldr .W32 .B8 false (.gpr _) (.Offset (.gpr _) _) |
    .moveWide .W64 .MOVZ (.gpr _) _ 0 |
    .logicalShift .W64 .ORR (.gpr _) .xzr (.gpr _) .LSL 0 |
    .addSubShift .W64 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0 |
    .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false |
    .addSubImm .W64 .SUBS (.gpr _) (.gpr _) 1 false |
    .cbz .W32 _ (.gpr _) _ | .cbz .W64 _ (.gpr _) _ |
    .b _ | .bCond .NE _ | .bCond .CS _ | .ret (.gpr 30) => true
  | _ => false

def bound : Nat := 6 + slots * 17 + 3

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Discv5.Model.NodeCount.Image.arm64Words
  reference := ∀ s final trace, Entry s → Completed s final trace →
    returnValues final = referenceResult s
  abi := ∀ s final trace, Entry s → Completed s final trace →
    final.pc = continuation s ∧ Preserves s final ∧ final.sp = s.sp
  memorySafety := ∀ s, Entry s →
    (∀ n reached, NativePrefix s n s reached →
      Preserves s reached ∧ reached.status = .Running) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed s read) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i)))
  termination := ∀ s, Entry s →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ bound) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ bound)
  concurrency := ∀ a b af bf x y, Entry a → Entry b → LeaseAgreement a b →
    Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnValues af = returnValues bf
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b af bf x y, Entry a → Entry b → DisclosedEq a b →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnValues af = returnValues bf
  timing := (∀ site : Fin 29, admitted instructions[site.val]! = true) ∧
    ∀ model a b af bf x y, Entry a → Entry b → PublicEq a b →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ s n reached, Entry s → NativePrefix s n s reached →
    reached.mem = s.mem ∧ reached.oracleIdx = s.oracleIdx ∧ reached.trace = s.trace

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.NodeCount.ARM64
