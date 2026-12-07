import Reference.Discv5ItemUIntEthLib
import Models.Discv5ItemUIntARM64

namespace Discv5.ItemUInt.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (trace : List Access) : Prop :=
  Retires s.pc s trace t ∧ t.pc = link s ∧ ∀ ev ∈ trace, ev.pc ≠ link s

def Granted (s : State) (ev : Access) : Prop :=
  (∀ j < 4, (code s).Contains (ev.pc + BitVec.ofNat 64 j)) ∧ s.mem.canExec ev.pc 4 = true ∧
    ∀ a width, ev.read = some (a,width) → s.mem.canRead a width = true ∧ ∀ j < width,
      (item s ≠ 0#64 ∧ (itemRegion s).Contains (a + BitVec.ofNat 64 j)) ∨
      (parsedBytes s ∧ (dataRegion s).Contains (a + BitVec.ofNat 64 j))

/-- The parsed message's item addresses, kind, length and accessible payload are public to
this architectural timing contract. The caller authenticates/decrypts the packet before
classifying these fields. The proof compares only first-return execution under that policy.
An event latency model also requires public translation, cache and scheduling context and
deployment evidence for independence from unrelated secrets. -/
def SamePublic (a b : State) : Prop :=
  a.pc = b.pc ∧ a.sp = b.sp ∧ link a = link b ∧ scratch a = scratch b ∧ item a = item b ∧
    (item a ≠ 0#64 → kind a = kind b) ∧
    (item a ≠ 0#64 → kind a = 1#64 → length a = length b) ∧
    (parsedBytes a → payloadOffset a = payloadOffset b ∧ payload a = payload b)

def PeerWrites (s : State) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬(code s).Contains w.1 ∧
    (item s ≠ 0#64 → ¬(itemRegion s).Contains w.1) ∧
    (parsedBytes s → ¬(dataRegion s).Contains w.1)

def applyWrites (memory : Memory) (writes : List (Address × BitVec 8)) : Memory :=
  writes.foldl (fun m w => m.write8 w.1 w.2) memory

def traceCost (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def LeafInstruction : Instr → Prop
  | .logicalShift .W64 .ORR (.gpr _) _ (.gpr _) .LSL _ => True
  | .moveWide .W64 .MOVZ (.gpr _) _ 0 => True
  | .cbz _ false (.gpr _) _ | .bCond .HI _ | .bCond .NE _ | .ret .lr => True
  | .ldr .W64 .X64 false (.gpr _) (.Offset .x2 _) => True
  | .ldr .W32 .B8 false (.gpr 13) (.Offset (.gpr 12) 0) |
    .ldr .W32 .B8 false (.gpr 13) (.PostIndex (.gpr 12) 1) => True
  | .addSubImm .W64 .SUBS _ (.gpr _) _ false => True
  | .addSubShift .W64 .ADD (.gpr _) (.gpr _) (.gpr _) .LSL 0 => True
  | _ => False

def ethlibResult (s : State) : Option Address :=
  ethlibReference (if item s = 0#64 then none else some ⟨kind s, length s, payload s⟩)

def ethlibValue (s : State) : Address :=
  if item s = 0#64 ∨ kind s ≠ 1#64 ∨ 8 < (length s).toNat then scratch s
  else (ethlibResult s).getD 0

def ethlibStatus (s : State) : Address :=
  if (ethlibResult s).isSome then 1 else 0

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.readReg64 .x0 = ethlibValue s ∧ t.readReg64 .x1 = ethlibStatus s
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = link s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace → (∀ ev ∈ trace, Granted s ev) ∧ t.mem = s.mem
  termination :=
    ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 51 ∧
      StepsUntil (program s.pc) (fun u => u.pc = link s) s t ∧
      (∀ other, StepsUntil (program s.pc) (fun u => u.pc = link s) s other →
        other.pc = link s → other = t)
  concurrency :=
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      ∀ ev ∈ trace,
        (∀ j < 4, ∀ w ∈ writes, ev.pc + BitVec.ofNat 64 j ≠ w.1) ∧
        (∀ a width, ev.read = some (a,width) → ∀ j < width, ∀ w ∈ writes, a + BitVec.ofNat 64 j ≠ w.1)) ∧
    (∀ s t trace writes, Entry s → Completed s t trace →
      applyWrites t.mem writes = applyWrites s.mem writes)
  publicTrace :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb ∧ af.pc = bf.pc ∧
      af.readReg64 .x0 = bf.readReg64 .x0 ∧ af.readReg64 .x1 = bf.readReg64 .x1
  timing :=
    ∀ cost a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost cost ta = traceCost cost tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s t trace, Retires s.pc s trace t → Preserves s t ∧ t.mem = s.mem)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.ItemUInt.ARM64
