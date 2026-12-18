import Proofs.Discv5DeriveKeysARM64Grants

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.HMACSHA256 (regionSlice_inside)
open Discv5.Imported.Secp256k1ECDH
open Discv5.Imported.Secp256k1ECDH.ARM64 (Resources linked LiftImage)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem AtECDH.resources {layout : LinkLayout} {s u : State} (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (loader : ECDHImage layout s)
    (kept : Forward s.mem u.mem) (live : u.status = .Running) : Resources u := by
  obtain ⟨stk, dst, key, peer, code⟩ := e.grants g kept
  obtain ⟨so, sk, sp, ok, op⟩ := e.separated h
  have tab := e.constants loader
  have valid := h.valid
  have stackIn := regionSlice_inside _ 0 1312 valid (by change 1312 ≤ 2160; decide)
  have outIn := regionSlice_inside _ 1336 33 valid (by change 1336 + 33 ≤ 2160; decide)
  refine ⟨⟨live, e.loaded loader, (e.bounds h).1, (e.bounds h).2, ?_, stk, key, sk, ok,
    peer, dst, code, sp, so, ?_, op, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e.pc]; exact loader.alignment
  · rw [e.stackSlice, e.region]
    exact fun p hit => loader.apart p ⟨stackIn _ hit.1, hit.2⟩
  · rw [e.outputSlice, e.region]
    exact fun p hit => loader.apart p ⟨outIn _ hit.1, hit.2⟩
  · change (readLimbs u.mem (u.pc + 0xa10#64 + 0xf28#64)).value = _
    rw [BitVec.add_assoc]
    exact tab.modulus
  · change u.mem.read64 (u.pc + 0xa10#64 + 0xf48#64) = _
    rw [BitVec.add_assoc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.inverse
  · change (readLimbs u.mem (u.pc + 0xa10#64 + 0xf50#64)).value = _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have one : (readLimbs u.mem (u.pc + 0x1960#64)).value = 0x1000003d1 := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.one
    rw [one]
    decide +kernel
  · change (readLimbs u.mem (u.pc + 0xa10#64 + 0xf70#64)).value = _
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.r2
  · change (readLimbs u.mem (u.pc + 0xa10#64 + 0x1058#64)).value = _
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.seven
  · change (readLimbs u.mem (u.pc + 0xa10#64 + 0x1098#64)).value = _
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.squareExponent
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.inverseExponent
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd, ARM64.orderOffset] using tab.order
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tab.triple

theorem Entered.call {layout : LinkLayout} {s t : State} (e : Entered s t)
    (h : Layout s) (g : Grants layout s) (loader : ECDHImage layout s) (live : s.status = .Running) :
    ∃ out events, Discv5.Imported.Secp256k1ECDH.ARM64.Call (ecdhEntry layout s t) out events (inputs s) := by
  have atCall := e.dispatch h layout
  apply (atCall.keys h).call (atCall.resources h g loader (e.forward layout) (e.live.trans live))
  rw [atCall.region, atCall.link]
  exact loader.away

end Discv5.DeriveKeys.ARM64
