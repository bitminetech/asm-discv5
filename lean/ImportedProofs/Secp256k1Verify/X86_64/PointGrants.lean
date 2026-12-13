import ImportedProofs.Secp256k1Verify.X86_64.PointGeometry
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def scalarBase (s : Cpu) : Val := s.rip + 0x6c0#64
def sumBase (s : Cpu) : Val := s.rip + 0x8c0#64

abbrev scalarImage := Secp256k1PointMul.X86_64.imageRegion
abbrev sumImage := Secp256k1PointAdd.X86_64.imageRegion

def scalarOffset (i : Secp256k1PointMul.X86_64.Image) : Nat := (scalarImage 0x6c0#64 i).base.toNat
def sumOffset (i : Secp256k1PointAdd.X86_64.Image) : Nat := (sumImage 0x8c0#64 i).base.toNat

theorem scalar_image_window (s : Cpu) (i : Secp256k1PointMul.X86_64.Image) :
    scalarImage (scalarBase s) i = regionSlice (linked s) (scalarOffset i) (scalarImage (scalarBase s) i).bytes := by
  cases i with
  | wrapper => rfl
  | add j => cases j with
    | wrapper =>
      simp only [scalarImage, Secp256k1PointMul.X86_64.imageRegion, Secp256k1PointMul.X86_64.imageAddress,
        scalarBase, Secp256k1PointMul.X86_64.addBase, Secp256k1PointAdd.X86_64.imageAddress,
        linked, regionSlice, BitVec.add_assoc]
      rfl
    | child op =>
      simp only [scalarImage, Secp256k1PointMul.X86_64.imageRegion, Secp256k1PointMul.X86_64.imageAddress,
        scalarBase, Secp256k1PointMul.X86_64.addBase, Secp256k1PointAdd.X86_64.imageAddress,
        linked, regionSlice, BitVec.add_assoc]
      cases op <;> rfl
  | double j => cases j with
    | wrapper =>
      simp only [scalarImage, Secp256k1PointMul.X86_64.imageRegion, Secp256k1PointMul.X86_64.imageAddress,
        scalarBase, Secp256k1PointMul.X86_64.doubleBase, Secp256k1PointDouble.X86_64.imageAddress,
        linked, regionSlice, BitVec.add_assoc]
      rfl
    | child op =>
      simp only [scalarImage, Secp256k1PointMul.X86_64.imageRegion, Secp256k1PointMul.X86_64.imageAddress,
        scalarBase, Secp256k1PointMul.X86_64.doubleBase, Secp256k1PointDouble.X86_64.imageAddress,
        linked, regionSlice, BitVec.add_assoc]
      cases op <;> rfl

theorem sum_image_window (s : Cpu) (i : Secp256k1PointAdd.X86_64.Image) :
    sumImage (sumBase s) i = regionSlice (linked s) (sumOffset i) (sumImage (sumBase s) i).bytes := by
  cases i with
  | wrapper => rfl
  | child op =>
    simp only [sumImage, Secp256k1PointAdd.X86_64.imageRegion, Secp256k1PointAdd.X86_64.imageAddress,
      sumBase, linked, regionSlice, BitVec.add_assoc]
    cases op <;> rfl

theorem scalar_image_fit (s : Cpu) (i : Secp256k1PointMul.X86_64.Image) :
    scalarOffset i + (scalarImage (scalarBase s) i).bytes ≤ 0x1998 := by
  change scalarOffset i + (scalarImage 0x6c0#64 i).bytes ≤ 0x1998
  cases i with
  | wrapper => decide +kernel
  | add j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

theorem sum_image_fit (s : Cpu) (i : Secp256k1PointAdd.X86_64.Image) :
    sumOffset i + (sumImage (sumBase s) i).bytes ≤ 0x1998 := by
  change sumOffset i + (sumImage 0x8c0#64 i).bytes ≤ 0x1998
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem Entry.return_before_window {s : Cpu} {a : Authority} (h : Entry s a)
    {earlier offset bytes : Nat} (before : earlier < offset) (fits : offset + bytes ≤ 0x1998)
    (positive : 0 < bytes) :
    ¬ (regionSlice (linked s) offset bytes).Contains (s.rip + BitVec.ofNat 64 earlier) := by
  have ext := h.image.extent
  change s.rip.toNat + 0x1998 ≤ 2 ^ 64 at ext
  have baseValue (n : Nat) (limit : n < 0x1998) :
      (s.rip + BitVec.ofNat 64 n).toNat = s.rip.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  intro hit
  have left : (s.rip + BitVec.ofNat 64 offset).toNat ≤
      (s.rip + BitVec.ofNat 64 earlier).toNat := hit.1
  rw [baseValue offset (by omega), baseValue earlier (by omega)] at left
  omega

theorem Entry.called_height {s out : Cpu} {a : Authority} (h : Entry s a)
    (sp : out.regs.get .rsp = s.regs.get .rsp - 896#64) : (out.regs.get .rsp).toNat % 16 = 8 := by
  have initial := h.room
  have room : 896 ≤ (s.regs.get .rsp).toNat := by omega
  have exactBase := frame_base_end (s.regs.get .rsp) 896 room
  have aligned := h.alignment
  rw [sp]
  omega

theorem Entry.point_slot_aligned {s : Cpu} {a : Authority} (h : Entry s a)
    (offset bytes : Nat) (offsetAligned : offset % 8 = 0) : (pointSlot s offset bytes).base.toNat % 8 = 0 := by
  have initial := h.room
  have room : 888 ≤ (s.regs.get .rsp).toNat := by omega
  have exactBase := frame_base_end (s.regs.get .rsp) 888 room
  have aligned := h.alignment
  rw [point_slot_base, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Discv5.Imported.Secp256k1Verify.X86_64
