import Proofs.Discv5DeriveKeysRISCV64SupplierAdmission

namespace Discv5.DeriveKeys.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.ModPow.RISCV64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Supplier.RISCV64 (Nested)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {layout : LinkLayout} {s u : CPU}

private theorem pool (c : Initial u.pc u) (off size : Nat)
    (multiple : (BitVec.ofNat 64 off).toNat % 8 = 0) (fits : off + size ≤ 400) :
    Readable u.mem (regionSlice (constants u.pc) off size) ∧
    (frame u).Disjoint (regionSlice (constants u.pc) off size) := by
  have inside := regionSlice_inside _ off size c.tableRead.valid fits
  exact ⟨⟨regionSlice_valid _ _ _ c.tableRead.valid fits,aligned_add _ _ c.tableAligned multiple,
    fun p hit => c.tableRead.read _ (inside p hit)⟩,
    fun p hit => c.frameTable p ⟨hit.1,inside p hit.2⟩⟩

private theorem modulus (p : Addr) : modulusTable p = regionSlice (constants p) 0 104 := by
  unfold modulusTable Crypto.Secp256k1.LiftX.RISCV64.modulusTable liftBase regionSlice constants
  simp only [BitVec.add_assoc]
  rfl

private theorem seven (p : Addr) : sevenTable p = regionSlice (constants p) 304 32 := by
  unfold sevenTable Crypto.Secp256k1.LiftX.RISCV64.sevenTable liftBase regionSlice constants
  simp only [BitVec.add_assoc]
  rfl

private theorem exponent (p : Addr) : exponentTable p = regionSlice (constants p) 368 32 := by
  unfold exponentTable Crypto.Secp256k1.LiftX.RISCV64.exponentTable liftBase regionSlice constants
  simp only [BitVec.add_assoc]
  rfl

theorem AtECDH.lift (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) (c : Initial u.pc u) : LiftRequirements u.pc u := by
  have exe := e.executable host kept
  obtain ⟨read,write,_,_,peer,_⟩ := e.grants g kept
  have tab := e.constants host.image
  have mod := pool c 0 104 (by decide) (by decide)
  have exp := pool c 368 32 (by decide) (by decide)
  have coeff := pool c 304 32 (by decide) (by decide)
  rw [← modulus] at mod
  rw [← exponent] at exp
  rw [← seven] at coeff
  refine ⟨c.codeAligned,(e.bounds h).1,(e.bounds h).2,⟨peer.extent,peer.aligned,peer.bytes⟩,
    ⟨read.extent,read.aligned,read.bytes⟩,⟨write.extent,write.aligned,write.bytes⟩,
    mod.1,exp.1,coeff.1,coeff.2,c.framePeer,mod.2,exp.2,c.loaded,
    fun op => c.executable (.lift (.field op)),c.executable (.lift .wrapper),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r
    cases r with
    | power => exact c.codeExtent (.lift .power)
    | multiply => exact c.codeExtent (.lift (.field .mul))
  · intro r
    cases r with
    | power => exact (c.executable (.lift .power)).align
    | multiply => exact (c.executable (.lift (.field .mul))).align
  · intro r
    cases r with
    | power => exact exe.fetch (.lift .power)
    | multiply => exact exe.fetch (.lift (.field .mul))
  · rw [modulus]
    simpa only [regionSlice,BitVec.add_zero] using c.primeLiteral
  · rw [modulus]
    simpa only [regionSlice,BitVec.add_zero] using c.inverseLiteral
  · rw [modulus]
    simp only [regionSlice,BitVec.add_zero]
    exact tab.one
  · rw [modulus]
    simp only [regionSlice,BitVec.add_zero]
    exact tab.r2
  · rw [seven]
    exact tab.seven
  · rw [exponent]
    exact tab.squareExponent

theorem AtECDH.nested (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) : Nested u.pc u := by
  have c := e.initial h g host kept
  exact ⟨c,e.lift h g host kept c,fun r => (e.executable host kept).fetch (.affine (.leaf r))⟩

end Discv5.DeriveKeys.RISCV64
