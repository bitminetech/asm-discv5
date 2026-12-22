import ImportedProofs.Secp256k1Sign.InitBadRightsRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

variable {s : CPU}

theorem extent (r : Image) : (codeRegion keyBase r).Valid := by
  obtain ⟨_,hi,_⟩ := present r
  unfold Region.Valid codeRegion
  dsimp only
  omega

theorem aligned_image (r : Image) : ((imagesAt keyBase).address r).toNat % 2 = 0 := by
  cases r with
  | main => decide +kernel
  | multiply op =>
    cases op with
    | main => decide +kernel
    | add a | double a =>
      cases a with
      | parent => decide +kernel
      | field kind => cases kind <;> decide +kernel
  | affine op =>
    cases op with
    | wrapper => decide +kernel
    | leaf kind => cases kind <;> decide +kernel

theorem geometry : Crypto.Secp256k1.PointMul.RISCV64.Geometry
    (Crypto.Secp256k1.PublicKey.RISCV64.mulBase keyBase) :=
  ⟨fun r => extent (.multiply (.add r)),fun r => extent (.multiply (.double r)),
    by decide +kernel,by decide +kernel⟩

theorem span_address (r : Image) (i : Nat) (hi : i < (codeRegion keyBase r).bytes) :
    let a := (imagesAt keyBase).address r
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i ∧ executable (a + BitVec.ofNat 64 i) := by
  obtain ⟨lo,upper,_⟩ := present r
  change i < byteLength ((imagesAt keyBase).bytes r) + 2 at hi
  dsimp only
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl,?_⟩
  unfold executable ordinary total
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mounted.loaded (m : Mounted s) : Linked.Loaded (imagesAt keyBase) s.mem := by
  constructor
  · intro r i hi
    obtain ⟨lo,upper,val⟩ := present r
    obtain ⟨addr,_⟩ := span_address r i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2))
    change UInt8.ofBitVec (s.mem.read8 ((imagesAt keyBase).address r + BitVec.ofNat 64 i)) = _
    rw [m.bytes _ (by omega) (by omega),addr,val i hi]
  · intro r i hi
    obtain ⟨_,exec⟩ := span_address r i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2))
    dsimp only
    rw [← m.perm _,text _ exec]
    simp

theorem Mounted.execute (m : Mounted s) (r : Image) (n : Nat) (hn : n ≤ (codeRegion keyBase r).bytes) :
    s.mem.canExec ((imagesAt keyBase).address r) n = true := by
  apply (allPerm_true_iff s.mem (·.x) _ n).mpr
  intro i hi
  rw [← m.perm _]
  exact text _ (span_address r i (Nat.lt_of_lt_of_le hi hn)).2

theorem Mounted.outside (m : Mounted s) (r : Image) (u : CPU) (pc : u.pc = s.reg 1) :
    (imagesAt keyBase).fetch r u = none := by
  unfold Linked.Images.fetch
  cases h : (imagesAt keyBase).decode r (u.pc - (imagesAt keyBase).address r).toNat with
  | none => rfl
  | some op =>
    have room := (imagesAt keyBase).decode_extent h
    obtain ⟨lo,hi,_⟩ := present r
    rw [pc,m.link,BitVec.toNat_sub,show (2097216 : Addr).toNat = 2097216 by rfl,Nat.mod_eq_of_lt (by omega)] at room
    omega

end Discv5.Init.RISCV64.Example
