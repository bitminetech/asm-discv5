import ImportedProofs.Discv5ENRDecode.ARM64SignatureSource

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Rlp.Reference (recordAt)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

namespace SignatureSource
variable {encoded table off wire rows s}
    (src : SignatureSource encoded table off wire rows s)
include src

theorem signatureRead :
    s.mem.canRead (s.mem.read64 (s.sp + 104#64) + 8#64) 8 = true := by
  rw [src.row]
  exact (pairTableRow src.memory.items src.memory.tableRead src.shape.2.1.1).readable ⟨1, by decide⟩

theorem interval {start len : Nat} (inside : start + len ≤ wire.size) :
    s.mem.canRead (s.readReg64 .x22 + BitVec.ofNat 64 start) len = true ∧
    ∀ a, Within (s.readReg64 .x22 + BitVec.ofNat 64 start) len a → encoded.Contains a := by
  rw [src.wireReg]
  refine ⟨src.memory.input.intervalRead src.wireRead inside, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have room := src.memory.input.fits
  exact fun _ h => sliceInRegion src.memory.input.sized.1 (off := off + start) (n := len) (by omega) h

theorem geometry (base : BitVec 64) (target : Callee → BitVec 64) :
    ContentGeometry base target wire rows s :=
  contentGeometry src.memory src.parsed src.shape src.range src.tableReg src.row

theorem copyGrants {base target sha keccak calls scratch out stack}
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (running : s.status = .Running) (resume : ¬ Within (target .copy) 48 (base + 0x418)) :
    (program base target).CodeLoaded s.mem ∧ SignatureCopyGrants base target s := by
  let call := signatureCopyEntry base target s
  have sig := pairTableRow src.memory.items src.memory.tableRead src.shape.2.1.1
  have sigRow : recordAt rows 1 = rows[1]'src.shape.2.1.1 := by
    simp [recordAt, Array.getElem?_eq_getElem src.shape.2.1.1]
  have ptr : call.readReg64 .x1 = s.readReg64 .x22 + BitVec.ofNat 64 (recordAt rows 1).offset := by
    change s.readReg64 .x22 + s.mem.read64 (s.mem.read64 (s.sp + 104#64) + 8#64) = _
    rw [src.row, sigRow]
    exact congrArg (s.readReg64 .x22 + ·) sig.offset
  have destination : call.readReg64 .x0 = scratch.base + 8#64 := by
    change s.readReg64 .x20 + 8#64 = _
    rw [mem.scratchPtr]
  have fit := decode_rowsWithin src.parsed 1 src.shape.2.1.1
  rw [src.shape.2.1.2.2] at fit
  have readable := src.interval fit
  have capacity := mem.capacity
  have intoScratch (a : BitVec 64) (h : Within (call.readReg64 .x0) 64 a) : scratch.Contains a := by
    rw [destination] at h
    exact sliceInRegion mem.layout.scratchValid (off := 8) (n := 64) (by omega) h
  refine ⟨mem.caller, Discv5.Bucket.ARM64.sp_aligned mem.aligned, src.slot, src.signatureRead,
    ⟨mem.images.copyLoaded, running, resume⟩, rfl, ?_, ?_, ?_, ?_⟩
  · change s.mem.canWrite (call.readReg64 .x0) 64 = true
    rw [destination]
    exact caller_region_write _ scratch mem.layout.scratchValid mem.scratchMap.write 8 64 (by omega)
  · change s.mem.canRead (call.readReg64 .x1) 64 = true
    rw [ptr]
    exact readable.1
  · rintro a ⟨i, hi, rfl⟩ write
    exact mem.scratchApart.copying _ ⟨caller_region_contains_offset _ mem.images.copyValid i hi,
      intoScratch _ write⟩
  · intro a read write
    change Within (call.readReg64 .x1) 64 a at read
    rw [ptr] at read
    exact mem.layout.encodedScratch a ⟨readable.2 a read, intoScratch a write⟩

end SignatureSource
end Discv5.ENRDecode.ARM64
