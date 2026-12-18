import Proofs.Discv5DeriveKeysRISCV64HashImage

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract extractCallee extractFrame ExtractCall extractStack)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem ExtractSite.inner (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage base s) :
    EntryCall base (extractCallee base u) (salt (inputs s)) (ikm secret) 88 64 136 := by
  have e := site.hmac h base
  have keyLength : (salt (inputs s)).bytes.size < 2 ^ 61 :=
    Nat.lt_of_le_of_lt e.data.saltLayout.2.2.2 (by change 88 - 24 < 2 ^ 61; decide)
  have msgLength : (ikm secret).bytes.size < 2 ^ 61 - 64 :=
    Nat.lt_of_le_of_lt e.data.ikmLayout.2.2.2 (by change 64 - 24 < 2 ^ 61 - 64; decide)
  refine ⟨e.resources h g i.toHashLayout, e.pc, ?_, e.data.saltLayout, e.data.ikmLayout,
    by change 88 < 2 ^ 64; decide, by change 64 < 2 ^ 64; decide, le_rfl, le_rfl,
    keyLength, msgLength, ?_, ?_, ?_, by decide, by decide,
    i.entry.transfer e.outside e.progress, i.key.transfer e.outside e.progress,
    i.finish.transfer e.outside e.progress, i.shaAt e.outside e.progress⟩
  · rw [Crypto.HKDFSHA256.RISCV64.extractCallee_link, BitVec.toNat_add]
    have even := i.extract.code.aligned
    simp only [BitVec.toNat_ofNat]; omega
  · change Crypto.HMACSHA256.EncodedByteList _ ((extractCallee base u).reg 10) _
    rw [e.saltPtr]; exact e.data.saltBytes
  · change Crypto.HMACSHA256.EncodedByteList _ ((extractCallee base u).reg 11) _
    rw [e.pointPtr]; exact e.data.ikmBytes
  · change Arm64.Memory.read64 _ ((extractCallee base u).reg 12) = _
    rw [e.scratchPtr]; exact e.data.capacity

theorem ExtractSite.call (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (target : (Setup.extract.link s).toNat % 2 = 0) :
    ExtractCall (hmacBase layout s) u (salt (inputs s)) (ikm secret) 88 64 136 := by
  have e := site.hmac h (hmacBase layout s)
  have f := site.frameWindow h
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  have rd := Crypto.ARM64.Imported.caller_region_read u.mem _ f.valid
    (fun p hit => (site.progress.readable g.stackRead).bytes p (f.inside p hit))
  have wr := Crypto.ARM64.Imported.caller_region_write u.mem _ f.valid
    (fun p hit => (site.progress.writable g.stackWrite).bytes p (f.inside p hit))
  refine ⟨site.address, ?_, ?_, ?_, ?_, ?_, i.extract.transfer site.outside site.progress,
    f.apart (e.keyWindow h) (by decide), f.apart (e.messageWindow h) (by decide),
    f.apart (e.scratchWindow h) (by decide), f.apart (e.macWindow h) (by decide),
    site.inner h g i⟩
  · exact (show u.reg 2#5 = frameSP s from site.stack).symm ▸ aligned
  · rw [show u.reg 2#5 = frameSP s from site.stack]; omega
  · rw [show u.reg 1#5 = Setup.extract.link s from site.link]; exact target
  · simpa only [BitVec.add_zero] using rd 0 8 (by change 0 + 8 ≤ 16; decide)
  · simpa only [BitVec.add_zero] using wr 0 8 (by change 0 + 8 ≤ 16; decide)

end Discv5.DeriveKeys.RISCV64
