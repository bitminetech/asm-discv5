import ImportedProofs.Discv5ENRDecode.ARM64SignatureMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Discv5.RLPHeader.ARM64 (output)
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_readable writeBytes_allPerm readBytes_length)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem SignatureSource.contentRegion {base target sha keccak calls encoded scratch out stack table off wire rows s}
    (src : SignatureSource encoded table off wire rows s)
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (resume : ¬ Within (target .copy) 48 (base + 0x450)) :
    ContentCopyRegion base target (contentHeaderEntry base target s) := by
  let e := contentHeaderEntry base target s
  have geo := src.geometry base target
  have capacity := mem.capacity
  have fit := contentWithinHashCapacity geo src.range
  change (rebuiltContent e).length ≤ 245 at fit
  simp only [rebuiltContent, List.length_append, readBytes_length] at fit
  have dst : (output e).base = scratch.base + 72#64 := geo.destination.trans (by rw [mem.scratchPtr]; rfl)
  have source : s.mem.canRead (contentCopySource e) (contentCopyLength e) = true ∧
      ∀ a, Within (contentCopySource e) (contentCopyLength e) a → encoded.Contains a := by
    rw [show contentCopySource e = _ from geo.source, show contentCopyLength e = _ from geo.width]
    exact src.interval (by have := geo.suffixFits; omega)
  have header (a : BitVec 64) (hit : Within (output e).base (contentHeaderBytes e).length a) :
      scratch.Contains a := by
    rw [dst] at hit
    exact sliceInRegion mem.layout.scratchValid (off := 72) (by omega) hit
  have address : contentCopyDestination e =
      scratch.base + BitVec.ofNat 64 (72 + (contentHeaderBytes e).length) := by
    rw [contentCopyDestination, dst, BitVec.add_assoc, BitVec.ofNat_add]
  have dest (a : BitVec 64) (hit : Within (contentCopyDestination e) (contentCopyLength e) a) :
      scratch.Contains a := by
    rw [address] at hit
    exact sliceInRegion mem.layout.scratchValid (off := 72 + (contentHeaderBytes e).length) (by omega) hit
  have keep (a : BitVec 64) (outside : ¬ scratch.Contains a) :
      (contentAfterHeader e).cells a = s.mem.cells a :=
    writeBytes_outside s.mem _ _ _ (fun hit => outside (header a hit))
  have separate (a : BitVec 64) (h : Within (target .copy) 48 a) : ¬ scratch.Contains a := by
    obtain ⟨i, hi, rfl⟩ := h
    exact fun hit => mem.scratchApart.copying _ ⟨caller_region_contains_offset _ mem.images.copyValid i hi, hit⟩
  have prior (a : BitVec 64) (hit : Within (contentCopySource e) (contentCopyLength e) a) :
      ¬ Within (output e).base (contentHeaderBytes e).length a :=
    fun h => mem.layout.encodedScratch a ⟨source.2 a hit, header a h⟩
  refine ⟨codeLoaded_sameCells mem.caller (fun i hi => keep _ (mem.codeApart i hi).2.1),
    copyImage_ofSameCells mem.images.copyLoaded (fun i hi => keep _ (separate _ ⟨i, hi, rfl⟩)),
    resume, ?_, ?_, fun a h w => separate a h (dest a w),
    fun a h w => mem.layout.encodedScratch a ⟨source.2 a h, dest a w⟩, prior⟩
  · change (contentAfterHeader e).canRead (contentCopySource e) (contentCopyLength e) = true
    rw [contentAfterHeader, writeBytes_readable _ _ _ _ _ prior]
    exact source.1
  · change (contentAfterHeader e).canWrite (contentCopyDestination e) (contentCopyLength e) = true
    rw [contentAfterHeader, Memory.canWrite, writeBytes_allPerm, address]
    exact caller_region_write _ scratch mem.layout.scratchValid mem.scratchMap.write
      (72 + (contentHeaderBytes e).length) (contentCopyLength e) (by omega)

end Discv5.ENRDecode.ARM64
