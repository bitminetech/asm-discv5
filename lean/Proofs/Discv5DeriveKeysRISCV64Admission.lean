import Proofs.Discv5DeriveKeysRISCV64Grants

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Discv5.Imported.Secp256k1ECDH
open Discv5.Imported.Secp256k1ECDH.RISCV64 (Resources images Text instructions mulBase affineBase)
open Discv5.Imported.Secp256k1PointMul.RISCV64 (fetchRegion)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (codeRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

structure Executable (base : Address) (s : CPU) : Prop where
  code : ∀ i, CodeGrants ((images base).bytes i) ((images base).address i) s
  text : Text base instructions s
  lift : ∀ r, s.mem.canExec (Discv5.Imported.Secp256k1LiftX.RISCV64.fetchRegion (base + 0x16f0#64) r).base
    (Discv5.Imported.Secp256k1LiftX.RISCV64.fetchRegion (base + 0x16f0#64) r).bytes = true
  mul : ∀ r, s.mem.canExec (fetchRegion (mulBase base) r).base
    (fetchRegion (mulBase base) r).bytes = true
  affine : ∀ r, s.mem.canExec (codeRegion (affineBase base) r).base
    (codeRegion (affineBase base) r).bytes = true

structure ECDHPlatform (layout : LinkLayout) (s : CPU) : Prop where
  image : ECDHImage layout s
  code : Executable (ecdhBase layout s) s
  link : (s.pc + 0x4c#64).toNat % 2 = 0

variable {layout : LinkLayout} {s u : CPU}

theorem AtECDH.executable (e : AtECDH layout s u) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) : Executable u.pc u := by
  have code : Executable u.pc s := by rw [e.pc]; exact host.code
  have valid : (RISCV64.linked u).Valid := e.region.symm ▸ host.image.valid
  have within : Crypto.Keccak256.byteLength instructions ≤ 0x28e8 := by decide +kernel
  refine ⟨fun i => ⟨(code.code i).align, (kept.executable _ _).trans (code.code i).executable⟩,
    ⟨⟨?_, ?_⟩, code.text.executable.align, (kept.executable _ _).trans code.text.executable.executable⟩,
    fun r => (kept.executable _ _).trans (code.lift r),
    fun r => (kept.executable _ _).trans (code.mul r),
    fun r => (kept.executable _ _).trans (code.affine r)⟩
  · intro i j hj
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ valid j
      (Nat.lt_of_lt_of_le hj within)
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (e.cells host.image _ hit))).trans
      (code.text.loaded.bytes i j hj)
  · intro i j hj
    dsimp only
    rw [kept.perm]
    exact code.text.loaded.readOnly i j hj

theorem AtECDH.resources (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) : Resources u := by
  have loader := host.image
  have exe := e.executable host kept
  obtain ⟨read, write, dst, key, peer, code⟩ := e.grants g kept
  obtain ⟨so, sk, sp, ok, op⟩ := e.separated h
  have tab := e.constants loader
  have stackIn := regionSlice_inside _ 0 1392 h.valid (by change 1392 ≤ 2256; decide)
  have outIn := regionSlice_inside _ 1528 33 h.valid (by change 1528 + 33 ≤ 2256; decide)
  refine ⟨⟨e.loaded loader, exe.code, (e.bounds h).1, (e.bounds h).2, read, write,
    key.extent, key.bytes, sk, ok, peer.extent, peer.bytes, code, ?_, ?_, ?_, ?_, dst, sp, so, op⟩,
    ⟨tab.modulus, ?_, ?_, ?_, ?_, ?_⟩, exe.text, exe.lift, exe.mul, exe.affine, ?_, ?_, ?_⟩
  · rw [e.stackSlice, e.region]
    exact fun p hit => loader.apart p ⟨stackIn _ hit.1, hit.2⟩
  · rw [e.outputSlice, e.region]
    exact fun p hit => loader.apart p ⟨outIn _ hit.1, hit.2⟩
  · rw [e.link, e.region]; exact loader.away
  · rw [e.link]; exact host.link
  · have inv := tab.inverse
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at inv
    rw [inv]; rfl
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.r2
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.seven
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.one
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.squareExponent
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.inverseExponent
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd, RISCV64.orderOffset] using tab.orderValue
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.triple

theorem Entered.call {t : CPU} (e : Entered s t)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s) :
    ∃ out events, RISCV64.Call (ecdhEntry layout s t) out events (inputs s) := by
  have atCall := e.dispatch h layout
  exact (atCall.keys h).call (atCall.resources h g host (e.forward layout))

end Discv5.DeriveKeys.RISCV64
