import Proofs.Discv5ENRTextDecodeRISCV64Class
import Reference.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

inductive AlphabetRange
  | upper | lower | digit
  deriving DecidableEq

def AlphabetRange.sites : AlphabetRange → Fin 144 × Fin 144
  | .upper => (45, 46)
  | .lower => (47, 48)
  | .digit => (50, 51)

def AlphabetRange.origin : AlphabetRange → Nat
  | .upper => 65
  | .lower => 97
  | .digit => 48

def AlphabetRange.width : AlphabetRange → Nat
  | .digit => 10
  | _ => 26

def AlphabetRange.displacement : AlphabetRange → BitVec 13
  | .upper => -20
  | .lower => -28
  | .digit => -38

def AlphabetRange.after (range : AlphabetRange) (s : Machine) (base : Address)
    (byte : BitVec 8) : Machine :=
  afterRangeTest s base range.sites.1 range.sites.2 .x28 byte (-(BitVec.ofNat 12 range.origin))
    range.displacement range.origin range.width

def AlphabetRange.accepts (range : AlphabetRange) (byte : BitVec 8) : Prop :=
  range.origin ≤ byte.toNat ∧ byte.toNat < range.origin + range.width

instance (range : AlphabetRange) (byte : BitVec 8) : Decidable (range.accepts byte) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem valid_alphabet : ∀ byte : BitVec 8,
    (alphabet byte).isSome = true ↔
      AlphabetRange.upper.accepts byte ∨ AlphabetRange.lower.accepts byte ∨
      AlphabetRange.digit.accepts byte ∨ byte = 45#8 ∨ byte = 95#8 := by
  decide +kernel

def AlphabetRange.fallOffset : AlphabetRange → Address
  | .upper => 138
  | .lower => 146
  | .digit => 156

theorem validate_range_fall {s : Machine} {base : Address} {byte : BitVec 8}
    (range : AlphabetRange) (miss : ¬ range.accepts byte) :
    (range.after s base byte).regs.get? .PC = some (base + range.fallOffset) := by
  have fall : sitePC base range.sites.2 + BitVec.ofNat 64 (siteAt range.sites.2).encoding.width =
      base + range.fallOffset := by
    cases range <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl
  have pc := range_cursor (s:=s) (base:=base) range.sites.1 range.sites.2 .x28 byte
    (-(BitVec.ofNat 12 range.origin)) range.displacement range.origin range.width
  unfold AlphabetRange.accepts at miss
  rw [if_neg miss,fall] at pc
  exact pc

structure ValidateRangeGrant (range : AlphabetRange) (p : Placement) (s : Machine)
    (base : Address) (byte : BitVec 8) : Prop where
  cursor : Cursor p base range.sites.1 s
  source : GPR.x7.get s = some (byte.zeroExtend 64)
  threshold : GPR.x29.get s = some (BitVec.ofNat 64 range.width)
  branch : ExecutionBoundary p
    (afterRangeSub s base range.sites.1 .x28 byte (-(BitVec.ofNat 12 range.origin))) base
  aligned : Sail.BitVec.access (base+114#64) 0 = 0#1
  compressed : let sub := afterRangeSub s base range.sites.1 .x28 byte (-(BitVec.ofNat 12 range.origin))
    let state := put sub .nextPC (sitePC base range.sites.2 + BitVec.ofNat 64 (siteAt range.sites.2).encoding.width)
    (currentlyEnabled .Ext_Zca).run state = .ok true state

private theorem range_target (range : AlphabetRange) (base : Address) :
    sitePC base range.sites.2 + range.displacement.signExtend 64 = base + 114#64 := by
  cases range <;>
    change (base + _) + _ = base + _ <;>
    rw [BitVec.add_assoc] <;> rfl

theorem validate_range_observed {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (range : AlphabetRange) (entry : ValidateRangeGrant range p s base byte) :
    ObservedSteps base s (pcEvents base [(siteAt range.sites.1).offset,(siteAt range.sites.2).offset])
      (range.after s base byte) ∧
      (range.after s base byte).mem = s.mem ∧
      ((range.accepts byte) → (range.after s base byte).regs.get? .PC = some (base+114#64)) := by
  have aligned : Sail.BitVec.access (sitePC base range.sites.2 + range.displacement.signExtend 64) 0 = 0#1 := by
    rw [range_target]
    exact entry.aligned
  refine ⟨?_,range_memory _ _ _ _ _ _ _ _,?_⟩
  · exact range_test_observed _ _ .x7 _ .x29 _ _ _ _ _ entry.cursor entry.source entry.threshold
      (by decide) (by decide) (by cases range <;> rfl) (by cases range <;> rfl)
      (by cases range <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl)
      entry.branch aligned entry.compressed
      (by cases range <;> rfl) (by cases range <;> decide) (by cases range <;> decide)
  · intro hit
    have pc := range_cursor (s:=s) (base:=base) range.sites.1 range.sites.2 .x28 byte
      (-(BitVec.ofNat 12 range.origin)) range.displacement range.origin range.width
    unfold AlphabetRange.accepts at hit
    rw [if_pos hit,range_target] at pc
    exact pc

theorem validate_range {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (range : AlphabetRange) (entry : ValidateRangeGrant range p s base byte) :
    RunsFor base 2 s (range.after s base byte) ∧ (range.after s base byte).mem = s.mem ∧
      (range.accepts byte → (range.after s base byte).regs.get? .PC = some (base+114#64)) := by
  obtain ⟨run,mem,pc⟩ := validate_range_observed range entry
  exact ⟨run.monitored,mem,pc⟩

def symbolSite (underscore : Bool) : Fin 144 := if underscore then 55 else 53
def symbolByte (underscore : Bool) : BitVec 8 := if underscore then 95 else 45
def symbolDisp (underscore : Bool) : BitVec 13 := if underscore then -54 else -46

structure ValidateSymbolGrant (underscore : Bool) (p : Placement) (s : Machine)
    (base : Address) (byte : BitVec 8) : Prop where
  cursor : Cursor p base (symbolSite underscore) s
  source : GPR.x7.get s = some (byte.zeroExtend 64)
  expected : GPR.x17.get s = some ((symbolByte underscore).zeroExtend 64)
  aligned : Sail.BitVec.access (base+114#64) 0 = 0#1
  compressed : let br := symbolSite underscore
    let state := put s .nextPC (sitePC base br + BitVec.ofNat 64 (siteAt br).encoding.width)
    (currentlyEnabled .Ext_Zca).run state = .ok true state

theorem validate_symbol_observed {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (underscore : Bool) (entry : ValidateSymbolGrant underscore p s base byte) :
    let final := afterEqualTest s base (symbolSite underscore) byte (symbolByte underscore)
      (symbolDisp underscore)
    ObservedSteps base s [pcEvent base (siteAt (symbolSite underscore)).offset] final ∧ final.mem = s.mem ∧
      (byte = symbolByte underscore → final.regs.get? .PC = some (base+114#64)) := by
  intro final
  have destination : sitePC base (symbolSite underscore) + (symbolDisp underscore).signExtend 64 =
      base + 114#64 := by
    cases underscore <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl
  have aligned : Sail.BitVec.access
      (sitePC base (symbolSite underscore) + (symbolDisp underscore).signExtend 64) 0 = 0#1 := by
    rw [destination]
    exact entry.aligned
  have step := equal_test (symbolSite underscore) .x7 .x17 byte (symbolByte underscore)
    (symbolDisp underscore) entry.cursor entry.source entry.expected
    (by cases underscore <;> rfl) aligned entry.compressed
  refine ⟨one_plain _ entry.cursor.ordinary entry.cursor.pc step (by cases underscore <;> rfl),equal_memory _ _ _ _,?_⟩
  intro hit
  have pc := equal_pc (s:=s) (base:=base) (symbolSite underscore) byte
    (symbolByte underscore) (symbolDisp underscore)
  rw [if_pos hit,destination] at pc
  exact pc

theorem validate_symbol {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (underscore : Bool) (entry : ValidateSymbolGrant underscore p s base byte) :
    let final := afterEqualTest s base (symbolSite underscore) byte (symbolByte underscore)
      (symbolDisp underscore)
    RunsFor base 1 s final ∧ final.mem = s.mem ∧
      (byte = symbolByte underscore → final.regs.get? .PC = some (base+114#64)) := by
  obtain ⟨run,mem,pc⟩ := validate_symbol_observed underscore entry
  exact ⟨run.monitored,mem,pc⟩

theorem validate_symbol_fall {s : Machine} {base : Address} {byte : BitVec 8}
    (underscore : Bool) (miss : byte ≠ symbolByte underscore) :
    (afterEqualTest s base (symbolSite underscore) byte (symbolByte underscore)
      (symbolDisp underscore)).regs.get? .PC = some (base + if underscore then 172 else 164) := by
  have fall : sitePC base (symbolSite underscore) +
      BitVec.ofNat 64 (siteAt (symbolSite underscore)).encoding.width =
      base + if underscore then 172 else 164 := by
    cases underscore <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl
  have pc := equal_pc (s:=s) (base:=base) (symbolSite underscore) byte
    (symbolByte underscore) (symbolDisp underscore)
  rw [if_neg miss,fall] at pc
  exact pc

inductive ValidationConstant
  | upperLimit | digitLimit | dash | underscore

def ValidationConstant.site : ValidationConstant → Fin 144
  | .upperLimit => 44
  | .digitLimit => 49
  | .dash => 52
  | .underscore => 54

def ValidationConstant.destination : ValidationConstant → GPR
  | .upperLimit | .digitLimit => .x29
  | .dash | .underscore => .x17

def ValidationConstant.immediate : ValidationConstant → BitVec 12
  | .upperLimit => 26
  | .digitLimit => 10
  | .dash => 45
  | .underscore => 95

def ValidationConstant.next (k : ValidationConstant) (base : Address) : Address :=
  sitePC base k.site + BitVec.ofNat 64 (siteAt k.site).encoding.width

def ValidationConstant.state (k : ValidationConstant) (s : Machine) (base : Address) : Machine :=
  linear s k.destination (k.immediate.signExtend 64) (k.next base)

theorem validate_constant {p : Placement} {s : Machine} {base : Address}
    (k : ValidationConstant) (cursor : Cursor p base k.site s) :
    (retireWithin base).run s = .ok true (k.state s base) := by
  have insn : (siteAt k.site).scalar = .ITYPE (k.immediate,GPR.x0.index,k.destination.index,.ADDI) := by
    cases k <;> rfl
  have step := addi_at k.site .x0 k.destination k.immediate 0 cursor insn rfl
  have zero : (0 : Address) + k.immediate.signExtend 64 = k.immediate.signExtend 64 := BitVec.zero_add _
  dsimp only at step
  rw [zero] at step
  exact step

def rejectedByte (s : Machine) (base : Address) : Machine :=
  put (put (put s .nextPC (base+174#64)) .nextPC (base+326#64)) .PC (base+326#64)

theorem validate_reject {p : Placement} {s : Machine} {base : Address}
    (cursor : Cursor p base 56 s) (aligned : Sail.BitVec.access (base+326#64) 0 = 0#1)
    (compressed : let state := put s .nextPC (base+174#64)
      (currentlyEnabled .Ext_Zca).run state = .ok true state) :
    (retireWithin base).run s = .ok true (rejectedByte s base) := by
  have fall : sitePC base 56 + BitVec.ofNat 64 (siteAt 56).encoding.width = base+174#64 := by
    change base + 172#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have reject : sitePC base 56 + (154#21).signExtend 64 = base+326#64 := by
    change base + 172#64 + 154#64 = _
    rw [BitVec.add_assoc]
    rfl
  have proper : Sail.BitVec.access (sitePC base 56 + (154#21).signExtend 64) 0 = 0#1 := by
    rwa [reject]
  have enabled : let state := put s .nextPC (sitePC base 56 + BitVec.ofNat 64 (siteAt 56).encoding.width)
      (currentlyEnabled .Ext_Zca).run state = .ok true state := by
    rw [fall]
    exact compressed
  have step := jump_at 56 (154#21) cursor rfl proper enabled
  dsimp only at step
  rw [fall,reject] at step
  exact step

theorem validate_constant_observed {p : Placement} {s : Machine} {base : Address}
    (k : ValidationConstant) (cursor : Cursor p base k.site s) :
    ObservedSteps base s [pcEvent base (siteAt k.site).offset] (k.state s base) :=
  one_plain k.site cursor.ordinary cursor.pc (validate_constant k cursor) (by cases k <;> rfl)

theorem validate_reject_observed {p : Placement} {s : Machine} {base : Address}
    (cursor : Cursor p base 56 s) (aligned : Sail.BitVec.access (base+326#64) 0 = 0#1)
    (compressed : let state := put s .nextPC (base+174#64)
      (currentlyEnabled .Ext_Zca).run state = .ok true state) :
    ObservedSteps base s [pcEvent base 172] (rejectedByte s base) :=
  one_plain 56 cursor.ordinary cursor.pc (validate_reject cursor aligned compressed) rfl

end Discv5.ENRTextDecode.RISCV64
