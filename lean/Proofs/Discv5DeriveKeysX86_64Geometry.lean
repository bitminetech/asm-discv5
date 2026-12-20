import Proofs.Discv5DeriveKeysX86_64Frame

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

theorem Layout.workSlice {s : Cpu} (off bytes : Nat) :
    (⟨workspace s + BitVec.ofNat 64 off, bytes⟩ : Region) =
      regionSlice (stack s) (1272 + off) bytes := by
  simp only [workspace, regionSlice, stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem Layout.workInside {s : Cpu} (h : Layout s) (off bytes : Nat)
    (fit : off + bytes ≤ 752) (p : Address)
    (hit : (⟨workspace s + BitVec.ofNat 64 off, bytes⟩ : Region).Contains p) :
    (stack s).Contains p := by
  rw [Layout.workSlice] at hit
  exact regionSlice_inside _ _ _ h.valid (by change 1272 + off + bytes ≤ 2088; omega) _ hit

theorem Layout.outputAway {s : Cpu} (h : Layout s) : OutputAway (workspace s) (buffers s).keys := by
  intro i fit
  apply Crypto.ARM64.Imported.caller_outside_delta _ h.buffersValid.keys
  intro hit
  have valid : (⟨workspace s + 720#64, 32⟩ : Region).Valid := by
    rw [show (⟨workspace s + 720#64, 32⟩ : Region) = _ from Layout.workSlice (s := s) 720 32]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ h.valid (by change 1272 + 720 + 32 ≤ 2088; decide)
  have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ valid i fit
  exact h.buffersValid.distinct _ ⟨h.workInside 720 32 (by decide) _ inside, hit⟩

theorem AtECDH.stackSlice {s u : Cpu} {layout : LinkLayout} (e : AtECDH layout s u) :
    Crypto.Secp256k1.ECDH.X86_64.frame u = regionSlice (Discv5.DeriveKeys.X86_64.stack s) 0 1264 := by
  simp only [Crypto.Secp256k1.ECDH.X86_64.frame, e.stack, stackRegion, regionSlice, Discv5.DeriveKeys.X86_64.stack]
  congr 1
  bv_omega

theorem AtECDH.outputSlice {s u : Cpu} {layout : LinkLayout} (e : AtECDH layout s u) :
    Crypto.Secp256k1.ECDH.X86_64.output u = regionSlice (Discv5.DeriveKeys.X86_64.stack s) 1296 33 := by
  rw [Crypto.Secp256k1.ECDH.X86_64.output, e.out]
  exact Layout.workSlice 24 33

theorem AtECDH.bounds {s u : Cpu} {layout : LinkLayout} (e : AtECDH layout s u) (h : Layout s) :
    1264 ≤ (u.regs.get .rsp).toNat ∧ (u.regs.get .rsp).toNat % 16 = 8 := by
  have room : 2080 ≤ (s.regs.get .rsp).toNat := h.room
  have aligned : (s.regs.get .rsp).toNat % 16 = 8 := h.aligned
  rw [e.stack]
  simp [frameSP, BitVec.toNat_sub]
  omega

theorem AtECDH.separated {s u : Cpu} {layout : LinkLayout} (e : AtECDH layout s u) (h : Layout s) :
    (Crypto.Secp256k1.ECDH.X86_64.frame u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.output u) ∧
    (Crypto.Secp256k1.ECDH.X86_64.frame u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.input u) ∧
    (Crypto.Secp256k1.ECDH.X86_64.frame u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.peerInput u) ∧
    (Crypto.Secp256k1.ECDH.X86_64.output u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.input u) ∧
    (Crypto.Secp256k1.ECDH.X86_64.output u).Disjoint (Crypto.Secp256k1.ECDH.X86_64.peerInput u) := by
  rw [e.stackSlice, e.outputSlice, Crypto.Secp256k1.ECDH.X86_64.input, Crypto.Secp256k1.ECDH.X86_64.peerInput, e.privateKey, e.publicKey]
  have below := regionSlice_inside _ 0 1264 h.valid (by change 0 + 1264 ≤ 2088; decide)
  have output := regionSlice_inside _ 1296 33 h.valid (by change 1296 + 33 ≤ 2088; decide)
  exact ⟨regionSlices_disjoint _ _ _ _ _ h.valid (by decide) (by change 1296 + 33 ≤ 2088; decide),
    fun p pair => h.buffersValid.apart p (.inl (below p pair.1)) (.inl pair.2),
    fun p pair => h.buffersValid.apart p (.inl (below p pair.1)) (.inr (.inl pair.2)),
    fun p pair => h.buffersValid.apart p (.inl (output p pair.1)) (.inl pair.2),
    fun p pair => h.buffersValid.apart p (.inl (output p pair.1)) (.inr (.inl pair.2))⟩

end Discv5.DeriveKeys.X86_64
