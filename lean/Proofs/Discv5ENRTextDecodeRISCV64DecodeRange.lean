import Proofs.Discv5ENRTextDecodeRISCV64Validate

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def AlphabetRange.decodeSites : AlphabetRange → Fin 121 × Fin 121
  | .upper => (75, 76)
  | .lower => (77, 78)
  | .digit => (80, 81)

def AlphabetRange.decodeDisp : AlphabetRange → BitVec 13
  | .upper => 48
  | .lower => 32
  | .digit => 26

def AlphabetRange.decodeTarget : AlphabetRange → Address
  | .upper => 278
  | .lower => 270
  | .digit => 274

def AlphabetRange.decodeFall : AlphabetRange → Address
  | .upper => 234
  | .lower => 242
  | .digit => 252

def AlphabetRange.offset : AlphabetRange → Address
  | .upper => 0
  | .lower => 26
  | .digit => 52

def AlphabetRange.decodeState (kind : AlphabetRange) (s : Machine) (base : Address)
    (byte : BitVec 8) : Machine :=
  afterRangeTest s base kind.decodeSites.1 kind.decodeSites.2 .x7 byte (-(BitVec.ofNat 12 kind.origin))
    kind.decodeDisp kind.origin kind.width

structure DecodeRangeGrant (kind : AlphabetRange) (p : Placement) (s : Machine)
    (base : Address) (byte : BitVec 8) : Prop where
  start : Cursor p base kind.decodeSites.1 s
  source : GPR.x6.get s = some (byte.zeroExtend 64)
  limit : GPR.x28.get s = some (BitVec.ofNat 64 kind.width)
  branch : ExecutionBoundary p
    (afterRangeSub s base kind.decodeSites.1 .x7 byte (-(BitVec.ofNat 12 kind.origin))) base
  aligned : Sail.BitVec.access (base + kind.decodeTarget) 0 = 0#1
  compressed : let sub := afterRangeSub s base kind.decodeSites.1 .x7 byte (-(BitVec.ofNat 12 kind.origin))
    let state := put sub .nextPC (sitePC base kind.decodeSites.2 + BitVec.ofNat 64 (siteAt kind.decodeSites.2).encoding.width)
    (currentlyEnabled .Ext_Zca).run state = .ok true state

private theorem decode_dest (kind : AlphabetRange) (base : Address) :
    sitePC base kind.decodeSites.2 + kind.decodeDisp.signExtend 64 = base + kind.decodeTarget := by
  cases kind <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl

theorem decode_range_observed {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (kind : AlphabetRange) (entry : DecodeRangeGrant kind p s base byte) :
    ObservedSteps base s (pcEvents base [(siteAt kind.decodeSites.1).offset,(siteAt kind.decodeSites.2).offset])
      (kind.decodeState s base byte) := by
  have aligned : Sail.BitVec.access (sitePC base kind.decodeSites.2 + kind.decodeDisp.signExtend 64) 0 = 0#1 := by
    rw [decode_dest]
    exact entry.aligned
  exact range_test_observed _ _ .x6 _ .x28 _ _ _ _ _ entry.start entry.source entry.limit
    (by decide) (by decide) (by cases kind <;> rfl) (by cases kind <;> rfl)
    (by cases kind <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl)
    entry.branch aligned entry.compressed
    (by cases kind <;> rfl) (by cases kind <;> decide) (by cases kind <;> decide)

theorem decode_range {p : Placement} {s : Machine} {base : Address} {byte : BitVec 8}
    (kind : AlphabetRange) (entry : DecodeRangeGrant kind p s base byte) :
    RunsFor base 2 s (kind.decodeState s base byte) :=
  (decode_range_observed kind entry).monitored

theorem decode_range_pc (kind : AlphabetRange) (s : Machine) (base : Address) (byte : BitVec 8) :
    (kind.decodeState s base byte).regs.get? .PC =
      some (base + if kind.accepts byte then kind.decodeTarget else kind.decodeFall) := by
  have fall : sitePC base kind.decodeSites.2 + BitVec.ofNat 64 (siteAt kind.decodeSites.2).encoding.width =
      base + kind.decodeFall := by
    cases kind <;> change (base + _) + _ = base + _ <;> rw [BitVec.add_assoc] <;> rfl
  have pc := range_cursor (s:=s) (base:=base) kind.decodeSites.1 kind.decodeSites.2 .x7 byte
    (-(BitVec.ofNat 12 kind.origin)) kind.decodeDisp kind.origin kind.width
  rw [decode_dest,fall] at pc
  by_cases hit : kind.accepts byte
  · rw [if_pos hit]
    unfold AlphabetRange.accepts at hit
    rw [if_pos hit] at pc
    exact pc
  · rw [if_neg hit]
    unfold AlphabetRange.accepts at hit
    rw [if_neg hit] at pc
    exact pc

theorem decode_range_value (kind : AlphabetRange) (s : Machine) (base : Address) (byte : BitVec 8)
    (hit : kind.accepts byte) :
    GPR.x7.get (kind.decodeState s base byte) = some (BitVec.ofNat 64 (byte.toNat-kind.origin)) := by
  have step := range_result (s:=s) (base:=base) kind.decodeSites.1 kind.decodeSites.2 .x7 byte
    (-(BitVec.ofNat 12 kind.origin)) kind.decodeDisp kind.origin kind.width (by decide)
  have signed : (-(BitVec.ofNat 12 kind.origin)).signExtend 64 = -(BitVec.ofNat 64 kind.origin) := by
    cases kind <;> rfl
  rw [signed,← BitVec.sub_eq_add_neg] at step
  have fitByte := byte.isLt
  have fitOrigin : kind.origin ≤ 255 := by cases kind <;> decide
  have exactValue : byte.zeroExtend 64 - BitVec.ofNat 64 kind.origin =
      BitVec.ofNat 64 (byte.toNat-kind.origin) := by
    apply BitVec.eq_of_toNat_eq
    have lower : kind.origin ≤ byte.toNat := hit.1
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.zeroExtend,BitVec.toNat_setWidth]
    change byte.toNat < 256 at fitByte
    rw [Nat.mod_eq_of_lt (show kind.origin < 2^64 by omega),
      Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show byte.toNat-kind.origin < 2^64 by omega)]
    omega
  rw [exactValue] at step
  exact step


def lowerAdjusted (s : Machine) (base value : Address) :=
  linear s .x7 (value+26#64) (base+272#64)

def lowerFinished (s : Machine) (base value : Address) :=
  let stage := put (lowerAdjusted s base value) .nextPC (base+274#64)
  put (put stage .nextPC (base+278#64)) .PC (base+278#64)

def digitFinished (s : Machine) (base value : Address) :=
  linear s .x7 (value+52#64) (base+278#64)

theorem finish_lower_observed {p : Placement} {s : Machine} {base value : Address}
    (start : Cursor p base 87 s) (source : GPR.x7.get s = some value)
    (jump : ExecutionBoundary p (lowerAdjusted s base value) base)
    (aligned : Sail.BitVec.access (base+278#64) 0 = 0#1)
    (compressed : let stage := put (lowerAdjusted s base value) .nextPC (base+274#64)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage) :
    ObservedSteps base s (pcEvents base [270,272]) (lowerFinished s base value) := by
  have addPC : sitePC base 87 + BitVec.ofNat 64 (siteAt 87).encoding.width = base+272#64 := by
    change base + 270#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (lowerAdjusted s base value) := by
    have step := addi_at 87 .x7 .x7 26 value start rfl source
    dsimp only at step
    rw [addPC] at step
    exact step
  have target : sitePC base 88 + (6#21).signExtend 64 = base+278#64 := by
    change base + 272#64 + 6#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 88 + BitVec.ofNat 64 (siteAt 88).encoding.width = base+274#64 := by
    change base + 272#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have dest : Sail.BitVec.access (sitePC base 88 + (6#21).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact aligned
  have jumpPC : (lowerAdjusted s base value).regs.get? .PC = some (sitePC base 88) := read_put _ _ _
  have second : (retireWithin base).run (lowerAdjusted s base value) = .ok true (lowerFinished s base value) := by
    have step := jump_at 88 (6#21) ⟨jump,jumpPC⟩ rfl dest (by dsimp only; rw [fall]; exact compressed)
    dsimp only at step
    rw [target,fall] at step
    exact step
  exact (one_plain 87 start.ordinary start.pc first rfl).append (one_plain 88 jump jumpPC second rfl)

theorem finish_lower {p : Placement} {s : Machine} {base value : Address}
    (start : Cursor p base 87 s) (source : GPR.x7.get s = some value)
    (jump : ExecutionBoundary p (lowerAdjusted s base value) base)
    (aligned : Sail.BitVec.access (base+278#64) 0 = 0#1)
    (compressed : let stage := put (lowerAdjusted s base value) .nextPC (base+274#64)
      (currentlyEnabled .Ext_Zca).run stage = .ok true stage) :
    RunsFor base 2 s (lowerFinished s base value) :=
  (finish_lower_observed start source jump aligned compressed).monitored

theorem finish_digit_observed {p : Placement} {s : Machine} {base value : Address}
    (start : Cursor p base 89 s) (source : GPR.x7.get s = some value) :
    ObservedSteps base s [pcEvent base 274] (digitFinished s base value) := by
  have pc : sitePC base 89 + BitVec.ofNat 64 (siteAt 89).encoding.width = base+278#64 := by
    change base + 274#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have step := addi_at 89 .x7 .x7 52 value start rfl source
  dsimp only at step
  rw [pc] at step
  exact one_plain 89 start.ordinary start.pc step rfl

theorem finish_digit {p : Placement} {s : Machine} {base value : Address}
    (start : Cursor p base 89 s) (source : GPR.x7.get s = some value) :
    RunsFor base 1 s (digitFinished s base value) :=
  (finish_digit_observed start source).monitored

theorem decoded_range_reference : ∀ byte : BitVec 8, ∀ kind : Fin 3,
    let range := match kind.val with | 0 => AlphabetRange.upper | 1 => AlphabetRange.lower | _ => AlphabetRange.digit
    range.accepts byte →
      (alphabet byte).map (BitVec.zeroExtend 64) =
        some (BitVec.ofNat 64 (byte.toNat - range.origin) + range.offset) := by
  decide +kernel

end Discv5.ENRTextDecode.RISCV64
