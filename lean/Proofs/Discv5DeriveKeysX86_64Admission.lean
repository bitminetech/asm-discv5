import Proofs.Discv5DeriveKeysX86_64Grants

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1ECDH
open Discv5.Imported.Secp256k1ECDH.X86_64 (Resources familyAt scope routineBound_of_valid globalField)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure ECDHPlatform (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  image : ECDHImage layout s
  code : ∀ i, CodeAuthority ((familyAt (ecdhBase layout s)).bytes i)
    ((familyAt (ecdhBase layout s)).address i) a
  link : canonical (s.rip + 0x4a#64) = true

theorem limb_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

variable {layout : LinkLayout} {s u : Cpu} {a : Authority}

theorem AtECDH.executable (e : AtECDH layout s u) (host : ECDHPlatform layout s a)
    (i : X86_64.Image) : CodeAuthority ((familyAt u.rip).bytes i)
      ((familyAt u.rip).address i) (restrict (scope u) a) := by
  have original : CodeAuthority ((familyAt u.rip).bytes i) ((familyAt u.rip).address i) a := by
    rw [e.pc]; exact host.code i
  have valid : (X86_64.linked u).Valid := e.region.symm ▸ host.image.valid
  have inside := routineBound_of_valid (s := u) valid i
  constructor
  · intro j hj
    have hit := inside.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ inside.1 j hj)
    exact ⟨(original.code j hj).1, (original.code j hj).2, .inl (.inr (.inl hit))⟩
  · exact fun p executable write => original.separate p executable.1 write.1

theorem AtECDH.resources (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s a) (host : ECDHPlatform layout s a)
    (live : u.ms = none) : Resources u (restrict (scope u) a) := by
  have loader := host.image
  obtain ⟨read, write, dst, key, peer, code, link⟩ := e.grants g
  obtain ⟨so, sk, sp, ok, op⟩ := e.separated h
  have tab := e.constants loader
  have stackIn := regionSlice_inside _ 0 1264 h.valid (by change 1264 ≤ 2088; decide)
  have outIn := regionSlice_inside _ 1296 33 h.valid (by change 1296 + 33 ≤ 2088; decide)
  refine ⟨⟨live, e.loaded loader, e.executable host, code, key, sk, ok, peer, dst, read, write, link,
    (e.bounds h).1, (e.bounds h).2, sp, so, ?_, op, ?_, e.linkSeparate h, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ?_, restrict_scoped _ _, ?_, ?_⟩
  · rw [e.stackSlice, e.region]
    exact fun p hit => loader.apart p ⟨stackIn _ hit.1, hit.2⟩
  · rw [e.outputSlice, e.region]
    exact fun p hit => loader.apart p ⟨outIn _ hit.1, hit.2⟩
  · rw [e.link]; exact host.link
  · rw [e.link, e.region]; exact loader.away
  · rw [limb_view]; exact tab.modulus
  · rw [byteView_read64, globalField, tab.inverse]; rfl
  · rw [limb_view, globalField, tab.one]; decide +kernel
  · rw [limb_view]; exact tab.r2
  · have seven := tab.seven
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at seven
    rw [limb_view, seven]
    decide +kernel
  · rw [limb_view]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.squareExponent
  · rw [limb_view]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.inverseExponent
  · rw [e.pc]; exact loader.alignment
  · rw [limb_view]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, X86_64.orderOffset] using tab.orderValue
  · rw [limb_view]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.triple

theorem Entered.call {t : Cpu} (e : Entered s t)
    (h : Layout s) (g : Grants layout s a) (host : ECDHPlatform layout s a) :
    let child := ecdhEntry layout s t
    ∃ out events, X86_64.Call child out (restrict (scope child) a) events (inputs s) := by
  have atCall := e.dispatch h layout
  exact (atCall.keys h).call (atCall.resources h g host e.live)

end Discv5.DeriveKeys.X86_64
