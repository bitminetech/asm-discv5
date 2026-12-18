import Proofs.Discv5DeriveKeysARM64HashImage

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64 (extract extractCallee extractFrame ExtractCall extractProgram extractStack)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem ExtractSite.inner (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage base s) :
    EntryCall base (extractCallee base u) (salt (inputs s)) (ikm secret) 88 64 136 := by
  have e := site.hmac h base
  have keyLength : (salt (inputs s)).bytes.size < 2 ^ 61 :=
    Nat.lt_of_le_of_lt e.data.saltLayout.2.2.2 (by change 88 - 24 < 2 ^ 61; decide)
  have msgLength : (ikm secret).bytes.size < 2 ^ 61 - 64 :=
    Nat.lt_of_le_of_lt e.data.ikmLayout.2.2.2 (by change 64 - 24 < 2 ^ 61 - 64; decide)
  refine ⟨e.data.saltLayout, e.data.ikmLayout, le_rfl, le_rfl, by change 88 < 2 ^ 64; decide,
    keyLength, msgLength, ?_, ?_, ?_, by decide, by decide,
    e.resources h g i.toHashLayout, i.codeAt e.outside, e.pc, e.live⟩
  · rw [e.saltPtr]; exact e.data.saltBytes
  · rw [e.pointPtr]; exact e.data.ikmBytes
  · rw [e.scratchPtr]; exact e.data.capacity

theorem ExtractSite.call (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s) :
    ExtractCall (hmacBase layout s) u (salt (inputs s)) (ikm secret) 88 64 136 := by
  have e := site.hmac h (hmacBase layout s)
  have f := site.frameWindow h
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  have rd := Crypto.ARM64.Imported.caller_region_read u.mem _ f.valid
    (fun p hit => site.progress.read p 1 (g.stackWrite.bytes p (f.inside p hit)))
  have wr := Crypto.ARM64.Imported.caller_region_write u.mem _ f.valid
    (fun p hit => (site.progress.write p 1).trans (g.stackWrite.writes p (f.inside p hit)))
  refine ⟨site.address, site.live, site.stack.symm ▸ aligned, ?_,
    ?_, rd 8 8 (by change 8 + 8 ≤ 16; decide), ?_, wr 8 8 (by change 8 + 8 ≤ 16; decide),
    transferText i.extractAway i.extract site.outside,
    f.apart (e.keyWindow h) (by decide), f.apart (e.messageWindow h) (by decide),
    f.apart (e.scratchWindow h) (by decide), f.apart (e.macWindow h) (by decide),
    site.inner h g i⟩
  · rw [site.stack]; omega
  · simpa only [BitVec.add_zero] using rd 0 8 (by change 0 + 8 ≤ 16; decide)
  · simpa only [BitVec.add_zero] using wr 0 8 (by change 0 + 8 ≤ 16; decide)

end Discv5.DeriveKeys.ARM64
