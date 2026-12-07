import Models.Discv5NodeRemoveARM64

namespace Discv5.Requirements.NodeRemove.ARM64

open Arm64 Discv5.Baseline Discv5.Model.NodeRemove.ARM64
open Discv5.Reference.NodeCount (slotAddress slots)
open Discv5.Reference.NodeRemove (Store stores)

def nodeIndex (s : State) : Nat :=
  ((removed s).toNat - (tableBase s).toNat) / Discv5.Reference.NodeCount.slotSize

/-- The caller exclusively borrows the routing table and shares stable reads of
the state pointer and call time. Code and continuation are executable ordinary
memory. The continuation is outside the callee. The state pointer and table
must remain inside the live State allocation. -/
structure Entry (s : State) : Prop where
  call : CallEntry s (nodeIndex s)
  stateOffsetValid : (s.mem.read64 (scratch s + 8#64)).toNat + 2096 < 2^64
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (link s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (link s) 4 = true
  returnOutside : ∀ site : Fin 32, link s ≠ sitePC s.pc site

def referenceWrites (s : State) : List Store :=
  stores (inputData s) (tableBase s) (nodeIndex s) (currentTime s)

def Completed (s final : State) (trace : List Observation) : Prop :=
  Replay s.pc s trace final ∧ final.pc = link s

inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State} (inside : s.pc ≠ link initial)
      (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) : NativePrefix initial (n + 1) s final

def span (r : Region) (address : Address) (width : Nat) : Prop :=
  ∀ j < width, r.Contains (address + BitVec.ofNat 64 j)

def Allowed (s : State) : Access → Prop
  | .read a width =>
    s.mem.canRead a width = true ∧ (width = 1 ∨ width = 8) ∧
      (span (scratchExtent s) a width ∨ span (tableExtent (tableBase s)) a width)
  | .write a width =>
    s.mem.canWrite a width = true ∧ (width = 1 ∨ width = 8) ∧
      span (tableExtent (tableBase s)) a width

def OutsideUnchanged (s reached : State) : Prop :=
  ∀ a, ¬ (tableExtent (tableBase s)).Contains a → reached.mem.cells a = s.mem.cells a

/-- The call exposes routing metadata and addresses, including slot marker,
bucket and unsigned age. Call time is exposed only through the resulting
promotion write. Scratch registers and flags must be protected by the caller. -/
def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ scratch a = scratch b ∧ removed a = removed b ∧ tableBase a = tableBase b ∧
    link a = link b ∧ ∀ i < slots, inputData a i = inputData b i

/-- Peer effects outside the borrowed table and two scratch fields may vary.
Each comparable state is taken under the same exclusive table lease and
the same stable grants. Call time is included in the lease agreement. -/
def LeaseAgreement (a b : State) : Prop := PublicEq a b ∧ currentTime a = currentTime b

def DisclosedEq (a b : State) : Prop := PublicEq a b ∧ referenceWrites a = referenceWrites b

/-- This cost model charges the executed instruction sites and public access
addresses and widths. Physical time is conditional on the platform realizing
those costs in a common public starting environment, with operand-independent
instruction and ordinary-memory latencies. Speculation, asynchronous
effects, data-value-dependent hardware effects and peer-dependent contention
are outside this architectural observation model. -/
structure PublicTiming where
  retire : Address → Nat
  access : Access → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, access) => model.retire pc + (access.map model.access).getD 0).sum

def admitted : Instr → Bool
  | .ldr .W32 .B8 false (.gpr _) (.Offset (.gpr _) _) |
    .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr _) _) |
    .str .B8 _ (.Offset (.gpr _) _) |
    .str .X64 (.gpr _) (.Offset (.gpr _) _) |
    .moveWide .W32 .MOVZ (.gpr _) _ 0 |
    .moveWide .W64 .MOVZ (.gpr _) _ 0 |
    .logicalShift .W64 .ORR (.gpr _) .xzr (.gpr _) .LSL 0 |
    .addSubShift .W32 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0 |
    .addSubShift .W64 .SUBS .xzr (.gpr _) (.gpr _) .LSL 0 |
    .addSubImm .W32 .SUBS .xzr (.gpr _) _ false |
    .addSubImm .W64 .SUBS (.gpr _) (.gpr _) 1 false |
    .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false |
    .cbz .W64 false (.gpr _) _ | .bCond .NE _ | .bCond .CC _ | .ret (.gpr 30) => true
  | _ => false

def bound : Nat := 5 + 4 + slots * 15 + 8

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Discv5.Model.NodeRemove.Image.arm64Words
  reference := ∀ s final trace, Entry s → Completed s final trace →
    final.mem = (referenceWrites s).foldl applyStore s.mem
  abi := ∀ s final trace, Entry s → Completed s final trace →
    final.pc = link s ∧ Preserves s final ∧ final.sp = s.sp
  memorySafety := ∀ s, Entry s →
    (∀ n reached, NativePrefix s n s reached →
      Preserves s reached ∧ reached.status = .Running ∧ OutsideUnchanged s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ access ∈ trace.filterMap Prod.snd, Allowed s access) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧ span (codeExtent s.pc) event.1 4))
  termination := ∀ s, Entry s →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ bound) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ bound)
  concurrency := ∀ a b af bf x y, Entry a → Entry b → LeaseAgreement a b →
    Completed a af x → Completed b bf y →
    x = y ∧ referenceWrites a = referenceWrites b ∧
      af.mem = (referenceWrites a).foldl applyStore a.mem ∧
      bf.mem = (referenceWrites b).foldl applyStore b.mem
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b af bf x y, Entry a → Entry b → DisclosedEq a b →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = (referenceWrites a).foldl applyStore a.mem ∧
      bf.mem = (referenceWrites b).foldl applyStore b.mem
  timing := (∀ site : Fin 32, admitted instructions[site.val]! = true) ∧
    ∀ model a b af bf x y, Entry a → Entry b → PublicEq a b →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ s n reached, Entry s → NativePrefix s n s reached →
    OutsideUnchanged s reached ∧ reached.oracleIdx = s.oracleIdx ∧ reached.trace = s.trace

end Discv5.Requirements.NodeRemove.ARM64
