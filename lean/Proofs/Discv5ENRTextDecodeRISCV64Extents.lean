import Proofs.Discv5ENRTextDecodeRISCV64InputProjection

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.Bucket.RISCV64 (stackPointer slotAddress)

def capacityWord (p : Placement) (s : Machine) (output : Address) : Address :=
  mappedBytes (codeView p s) output 8

def inputRegion (p : Placement) (s : Machine) (input : Address) : Region :=
  ⟨input,(capacityWord p s input).toNat⟩

def outputRegion (p : Placement) (s : Machine) (output : Address) : Region :=
  ⟨output,max 8 (capacityWord p s output).toNat⟩

def scratchRegion (s : Machine) : Region :=
  ⟨stackPointer s - 112#64,112⟩

/-- A valid input ByteList and an output whose size word is readable even if
the advertised capacity is too small to hold a ByteList. The user address
limit ensures the RV64 capacity multiplication cannot wrap. -/
structure EntryExtents (p : Placement) (s : Machine) (base input output : Address) : Prop where
  code : (textRegion base).Valid
  inputExtent : (inputRegion p s input).Valid
  outputExtent : (outputRegion p s output).Valid
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackSize : 112 ≤ (stackPointer s).toNat
  offsetLower : 24 ≤ (textOffset p s input).toNat
  textFits : (textOffset p s input).toNat + (countWord p s input).toNat ≤ (inputRegion p s input).size
  userExtent : input.toNat + (inputRegion p s input).size ≤ 2^62

theorem slice_span {region : Region} (valid : region.Valid) (offset width : Nat)
    (fits : offset + width ≤ region.size) :
    Span region (region.base + BitVec.ofNat 64 offset) width := by
  intro i less
  simp only [Region.Valid] at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show offset + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + (offset + i) < 2^64 by omega)]
  omega

theorem input_count_bound {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) : (countWord p s input).toNat < 2^62 := by
  have fits := h.textFits
  have lower := h.offsetLower
  have userLimit := h.userExtent
  omega

theorem input_header_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) : Span (inputRegion p s input) (input+8#64) 16 := by
  have fits := h.textFits
  have lower := h.offsetLower
  exact slice_span h.inputExtent 8 16 (by omega)

theorem output_capacity_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) : Span (outputRegion p s output) output 8 := by
  have enough : 0 + 8 ≤ (outputRegion p s output).size := by
    change 8 ≤ max 8 (capacityWord p s output).toNat
    omega
  have span := slice_span h.outputExtent 0 8 enough
  change Span (outputRegion p s output) (output+0#64) 8 at span
  rw [BitVec.add_zero] at span
  exact span

theorem input_byte_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (i : Nat) (within : i < (countWord p s input).toNat) :
    Span (inputRegion p s input) (textOffset p s input + input + BitVec.ofNat 64 i) 1 := by
  have addr : textOffset p s input + input + BitVec.ofNat 64 i =
      (inputRegion p s input).base + BitVec.ofNat 64 ((textOffset p s input).toNat + i) := by
    change textOffset p s input + input + BitVec.ofNat 64 i = input + _
    rw [BitVec.add_comm (textOffset p s input) input,BitVec.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [addr]
  have fit := h.textFits
  exact slice_span h.inputExtent _ _ (by omega)

theorem output_byte_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (i : Nat) (valid : 24 + i < (capacityWord p s output).toNat) :
    Span (outputRegion p s output) (output+24#64 + BitVec.ofNat 64 i) 1 := by
  rw [BitVec.add_assoc,show 24#64 = BitVec.ofNat 64 24 from rfl,← BitVec.ofNat_add]
  have fit : 24 + i + 1 ≤ (outputRegion p s output).size := by change _ ≤ max 8 (capacityWord p s output).toNat; omega
  exact slice_span h.outputExtent _ _ fit

theorem output_metadata_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (valid : 24 ≤ (capacityWord p s output).toNat) :
    Span (outputRegion p s output) (output+8#64) 16 := by
  have fit : 8 + 16 ≤ (outputRegion p s output).size := by change _ ≤ max 8 (capacityWord p s output).toNat; omega
  exact slice_span h.outputExtent _ _ fit

theorem scratch_valid {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) : (scratchRegion s).Valid := by
  have enough : 112#64 ≤ stackPointer s := h.stackSize
  unfold Region.Valid scratchRegion
  rw [BitVec.toNat_sub_of_le enough]
  have bound := (stackPointer s).isLt
  change 112 ≤ (stackPointer s).toNat at enough
  change (stackPointer s).toNat - 112 + 112 ≤ 2^64
  omega

theorem scratch_slot_span {p : Placement} {s : Machine} {base input output : Address}
    (h : EntryExtents p s base input output) (i : Nat) (valid : i < 13) :
    Span (scratchRegion s) (slotAddress s i) 8 :=
  slice_span (scratch_valid h) (8 * i) 8 (by change 8 * i + 8 ≤ 112; omega)

end Discv5.ENRTextDecode.RISCV64
