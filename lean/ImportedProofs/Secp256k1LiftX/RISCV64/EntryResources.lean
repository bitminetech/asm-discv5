import ImportedProofs.Secp256k1LiftX.RISCV64.CoordinateGrants
import ImportedProofs.Secp256k1LiftX.RISCV64.FieldWorkspace
import ImportedProofs.Secp256k1LiftX.RISCV64.LocalGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index frameSlot_mem)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.P256.PointLoad.RISCV64 (coordinateReads)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

structure EntryResources (s : CPU) : Prop where
  ready : Grants s.pc s
  stackSize : 512 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  linkEven : (s.reg 1).toNat % 2 = 0
  stackRead : Readable s.mem (stackAt s)
  stackWrite : Writable s.mem (stackAt s)
  inputValid : (inputAt s).Valid
  inputRead : ∀ p, (inputAt s).Contains p → s.mem.canRead p 1 = true
  outputRead : Readable s.mem (outputAt s)
  outputWrite : Writable s.mem (outputAt s)
  imageRead : Readable s.mem (imageAt s)
  executable : ∀ r, s.mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true
  stackInput : (stackAt s).Disjoint (inputAt s)
  stackOutput : (stackAt s).Disjoint (outputAt s)
  stackImage : (stackAt s).Disjoint (imageAt s)
  outputInput : (outputAt s).Disjoint (inputAt s)
  outputImage : (outputAt s).Disjoint (imageAt s)

private theorem frame_offset (slot : FrameSlot) (member : slot ∈ frameSlots) :
    192 + 8 * slot.index + 8 ≤ 304 := by
  have finite : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have size := of_decide_eq_true (List.all_eq_true.mp finite slot member)
  omega

theorem stackAddress (s : CPU) (off : Nat) :
    (stackAt s).base + BitVec.ofNat 64 (208 + off) =
      s.reg 2 - 304#64 + BitVec.ofNat 64 off := by
  unfold stackAt Crypto.HMACSHA256.stackRegion
  rw [BitVec.ofNat_add]
  bv_omega

theorem EntryResources.frame {s : CPU} (c : EntryResources s) : FramePermissions s := by
  constructor
  · intro slot member
    rw [← stackAddress]
    exact c.stackWrite.window _ (by omega)
      (by have fit := frame_offset slot member; change _ ≤ 512; omega)
  · intro slot member
    rw [← stackAddress]
    exact c.stackRead.window _ (by omega)
      (by have fit := frame_offset slot member; change _ ≤ 512; omega)
  · have read := caller_region_read s.mem (inputAt s) c.inputValid c.inputRead 0 1 (by change 1 ≤ 33; decide)
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, inputAt] using read

def saveArea (s : CPU) : Region := regionSlice (stackAt s) 400 104

theorem saveArea_base (s : CPU) : (saveArea s).base = savedBase s := by
  unfold saveArea regionSlice stackAt Crypto.HMACSHA256.stackRegion savedBase
  bv_omega

theorem EntryResources.outside_save {s : CPU} (c : EntryResources s) (p : Addr)
    (away : ¬(stackAt s).Contains p) : 104 ≤ (p - savedBase s).toNat := by
  let r := saveArea s
  have fits : 400 + 104 ≤ (stackAt s).bytes := by change 504 ≤ 512; decide
  have valid := regionSlice_valid (stackAt s) 400 104 c.stackRead.extent fits
  by_contra! h
  have hit : r.Contains (r.base + BitVec.ofNat 64 (p - savedBase s).toNat) :=
    caller_region_contains_offset r valid _ h
  have addr : r.base + BitVec.ofNat 64 (p - savedBase s).toNat = p := by
    rw [show r.base = savedBase s from saveArea_base s, BitVec.ofNat_toNat]
    bv_omega
  rw [addr] at hit
  exact away (regionSlice_inside _ _ _ c.stackRead.extent fits p hit)

theorem EntryResources.input_not_saved {s : CPU} (c : EntryResources s) :
    104 ≤ (s.reg 11 - savedBase s).toNat := by
  apply c.outside_save
  intro inside
  apply c.stackInput _ ⟨inside, ?_⟩
  have hit := caller_region_contains_offset (inputAt s) c.inputValid 0 (by change 0 < 33; decide)
  simpa [inputAt] using hit

private theorem coordinate_members {base : Addr} {a : Access} (member : a ∈ coordinateReads base 1) :
    ∃ i : Nat, i < 33 ∧ a = Access.read (base + BitVec.ofNat 64 i) .byte := by
  unfold coordinateReads at member
  obtain ⟨start, inStart, hit⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp hit with eq | rest
  · refine ⟨start, ?_, eq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inStart
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp rest
    refine ⟨start + (j + 1), ?_, by simp only [BitVec.ofNat_add]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inStart
    have bound := List.mem_range.mp hj
    omega

set_option maxRecDepth 12000 in
theorem EntryResources.coordinate {s : CPU} (c : EntryResources s) :
    DataGrants coordinateCode (tagged s) := by
  have first := frame_replay s c.ready c.frame
  have tag := tag_effect s c.input_not_saved
  apply coordinate_grants
  · intro a seen
    have h := coordinate_members seen
    obtain ⟨i, fit, rfl⟩ := h
    rw [tag.input]
    apply first.keeps_access
    have readable := caller_region_read s.mem (inputAt s) c.inputValid c.inputRead i 1 (by change _ ≤ 33; omega)
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, inputAt] using readable
  · intro off member
    rw [tag.modulus]
    apply first.keeps_access
    have slice := Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice
      c.imageRead 0x1068 32 (by decide) (by change 0x1068 + 32 ≤ 0x11f8; decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact slice.window 0 (by decide) (by change _ ≤ 32; decide)
    · exact slice.window 8 (by decide) (by change _ ≤ 32; decide)
    · exact slice.window 16 (by decide) (by change _ ≤ 32; decide)
    · exact slice.window 24 (by decide) (by change _ ≤ 32; decide)

end Discv5.Imported.Secp256k1LiftX.RISCV64
