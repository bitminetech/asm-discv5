import Proofs.Discv5DeriveKeysRISCV64Frame

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion regionSlice_inside regionSlices_disjoint)
open Crypto.Secp256k1.ECDH.RISCV64 (frame peerInput input output)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

theorem Layout.workSlice {s : CPU} (off bytes : Nat) :
    (⟨workspace s + BitVec.ofNat 64 off, bytes⟩ : Region) =
      regionSlice (stack s) (1504 + off) bytes := by
  simp only [workspace, regionSlice, stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem Layout.workInside {s : CPU} (h : Layout s) (off bytes : Nat)
    (fit : off + bytes ≤ 752) (p : Address)
    (hit : (⟨workspace s + BitVec.ofNat 64 off, bytes⟩ : Region).Contains p) :
    (stack s).Contains p := by
  rw [Layout.workSlice] at hit
  exact regionSlice_inside _ _ _ h.valid (by change 1504 + off + bytes ≤ 2256; omega) _ hit

theorem Layout.outputAway {s : CPU} (h : Layout s) : OutputAway (workspace s) (buffers s).keys := by
  intro i fit
  apply Crypto.ARM64.Imported.caller_outside_delta _ h.buffersValid.keys
  intro hit
  have valid : (⟨workspace s + 720#64, 32⟩ : Region).Valid := by
    rw [show (⟨workspace s + 720#64, 32⟩ : Region) = _ from Layout.workSlice (s := s) 720 32]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ h.valid (by change 1504 + 720 + 32 ≤ 2256; decide)
  have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ valid i fit
  exact h.buffersValid.distinct _ ⟨h.workInside 720 32 (by decide) _ inside, hit⟩

theorem AtECDH.stackSlice {s u : CPU} {layout : LinkLayout} (e : AtECDH layout s u) :
    Crypto.Secp256k1.ECDH.RISCV64.frame u = regionSlice (Discv5.DeriveKeys.RISCV64.stack s) 0 1392 := by
  simp only [Crypto.Secp256k1.ECDH.RISCV64.frame, show u.reg 2#5 = frameSP s from e.stack, stackRegion, regionSlice, Discv5.DeriveKeys.RISCV64.stack]
  congr 1
  bv_omega

theorem AtECDH.outputSlice {s u : CPU} {layout : LinkLayout} (e : AtECDH layout s u) :
    Crypto.Secp256k1.ECDH.RISCV64.output u = regionSlice (Discv5.DeriveKeys.RISCV64.stack s) 1528 33 := by
  rw [Crypto.Secp256k1.ECDH.RISCV64.output, show u.reg 12#5 = _ from e.out]
  exact Layout.workSlice 24 33

theorem AtECDH.bounds {s u : CPU} {layout : LinkLayout} (e : AtECDH layout s u) (h : Layout s) :
    1392 ≤ (u.reg 2).toNat ∧ (u.reg 2).toNat % 16 = 0 := by
  have room : 2256 ≤ (s.reg 2#5).toNat := h.room
  have aligned : (s.reg 2#5).toNat % 16 = 0 := h.aligned
  rw [e.stack]
  simp [frameSP, BitVec.toNat_sub]
  omega

theorem AtECDH.separated {s u : CPU} {layout : LinkLayout} (e : AtECDH layout s u) (h : Layout s) :
    (Crypto.Secp256k1.ECDH.RISCV64.frame u).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.output u) ∧
    (Crypto.Secp256k1.ECDH.RISCV64.frame u).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.input u) ∧
    (Crypto.Secp256k1.ECDH.RISCV64.frame u).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.peerInput u) ∧
    (Crypto.Secp256k1.ECDH.RISCV64.output u).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.input u) ∧
    (Crypto.Secp256k1.ECDH.RISCV64.output u).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.peerInput u) := by
  rw [e.stackSlice, e.outputSlice, Crypto.Secp256k1.ECDH.RISCV64.input, Crypto.Secp256k1.ECDH.RISCV64.peerInput,
    show u.reg 11#5 = _ from e.privateKey, show u.reg 10#5 = _ from e.publicKey]
  have below := regionSlice_inside _ 0 1392 h.valid (by change 0 + 1392 ≤ 2256; decide)
  have output := regionSlice_inside _ 1528 33 h.valid (by change 1528 + 33 ≤ 2256; decide)
  exact ⟨regionSlices_disjoint _ _ _ _ _ h.valid (by decide) (by change 1528 + 33 ≤ 2256; decide),
    fun p pair => h.buffersValid.apart p (.inl (below p pair.1)) (.inl pair.2),
    fun p pair => h.buffersValid.apart p (.inl (below p pair.1)) (.inr (.inl pair.2)),
    fun p pair => h.buffersValid.apart p (.inl (output p pair.1)) (.inl pair.2),
    fun p pair => h.buffersValid.apart p (.inl (output p pair.1)) (.inr (.inl pair.2))⟩

end Discv5.DeriveKeys.RISCV64
