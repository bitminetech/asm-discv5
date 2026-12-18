import Proofs.Discv5DeriveKeysX86_64HashImage

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract extractCallee extractFrame ExtractCall extractReturnSlot extractCodeRegion ExtractTextRights)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

theorem ExtractSite.inner (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage base s a) :
    EntryCall base (extractCallee base u) (salt (inputs s)) (ikm secret) 88 64 136
      (hashRights base u a) := by
  have e := site.hmac h base
  have keyLength : (salt (inputs s)).bytes.size < 2 ^ 61 :=
    Nat.lt_of_le_of_lt e.data.saltLayout.2.2.2 (by change 88 - 24 < 2 ^ 61; decide)
  have msgLength : (ikm secret).bytes.size < 2 ^ 61 - 64 :=
    Nat.lt_of_le_of_lt e.data.ikmLayout.2.2.2 (by change 64 - 24 < 2 ^ 61 - 64; decide)
  refine ⟨e.data.saltLayout, e.data.ikmLayout, le_rfl, le_rfl, by change 88 < 2 ^ 64; decide,
    keyLength, msgLength, ?_, ?_, ?_, by decide, by decide,
    e.pc, e.live, e.direction, site.resources h g i.toHashLayout,
    i.entry.transfer e.outside, i.key.transfer e.outside, i.shaAt e.outside,
    site.fetch h g i⟩
  · rw [e.saltPtr]; exact e.data.saltBytes
  · rw [e.pointPtr]; exact e.data.ikmBytes
  · rw [byteView_read64, e.scratchPtr]; exact e.data.capacity

theorem ExtractSite.call (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage (hmacBase layout s) s a)
    (target : canonical (Setup.extract.link s) = true) :
    ExtractCall (hmacBase layout s) u (salt (inputs s)) (ikm secret) 88 64 136
      (hashRights (hmacBase layout s) u a) := by
  have e := site.hmac h (hmacBase layout s)
  have f := site.frameWindow h
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  have l := site.linkWindow h
  refine ⟨site.address, site.live, site.direction, i.extract.transfer site.outside,
    ?_, ?_, ?_, ?_, ?_, l.valid,
    f.apart (e.keyWindow h) (by decide), f.apart (e.messageWindow h) (by decide),
    f.apart (e.scratchWindow h) (by decide), f.apart (e.macWindow h) (by decide),
    l.apart (e.scratchWindow h) (by decide), l.apart (e.macWindow h) (by decide),
    site.inner h g i⟩
  · intro j hj
    obtain ⟨canon, exec, text⟩ := i.extract.rights j hj
    exact ⟨canon, ⟨exec, .inl (.inr (.inl (caller_region_contains_offset _ i.extract.valid j hj)))⟩,
      fun hw => text hw.1⟩
  · rintro _ ⟨j, bound, rfl⟩
    change j < 8 at bound
    have hit := caller_region_contains_offset _ f.valid j (show j < 16 by omega)
    obtain ⟨canon, grant⟩ := g.stackWrite.write _ (f.inside _ hit)
    exact ⟨canon, grant, .inl hit⟩
  · rintro _ ⟨j, bound, rfl⟩
    have hit := caller_region_contains_offset _ l.valid j bound
    obtain ⟨canon, grant⟩ := g.stackRead.read _ (l.inside _ hit)
    exact ⟨canon, grant, .inl (.inr (.inr (.inl hit)))⟩
  · change canonical (returnPC u) = true
    rw [site.link]; exact target
  · rw [site.stack]
    simp [BitVec.toNat_sub]; omega

end Discv5.DeriveKeys.X86_64
