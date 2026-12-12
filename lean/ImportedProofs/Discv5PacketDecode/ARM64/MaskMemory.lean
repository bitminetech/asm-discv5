import ImportedProofs.Discv5PacketDecode.ARM64.PrepareMask
import ImportedProofs.Discv5PacketDecode.ARM64.CopyEntry
import Proofs.Discv5BucketARM64Memory

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (Within)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def maskMemory (s : State) (packet : ByteList) : Memory :=
  let iv := ((frameMem s 96#64).write64 (s.readReg64 .x2) (s.mem.read64 (packetPayload s packet))).write64
    (s.readReg64 .x2 + 8#64) (s.mem.read64 (packetPayload s packet + 8#64))
  listHeader (listHeader iv (localBase s) 520#64 (selectedSize s packet)) (localBase s + 520#64) 520#64 0#64

theorem Readable.slice {m : Memory} {r : Region} (access : Readable m r)
    (off size : Nat) (fit : off + size ≤ r.bytes) : Readable m (regionSlice r off size) :=
  ⟨regionSlice_valid r off size access.valid fit,
    fun p h => access.bytes p (regionSlice_inside r off size access.valid fit p h)⟩

theorem Writable.slice {m : Memory} {r : Region} (access : Writable m r)
    (off size : Nat) (fit : off + size ≤ r.bytes) : Writable m (regionSlice r off size) :=
  ⟨access.toReadable.slice off size fit, fun p h => access.writes p (regionSlice_inside r off size access.valid fit p h)⟩

theorem maskMemory_read (s : State) (packet : ByteList) (p : Addr) (width : Nat)
    (read : s.mem.canRead p width = true) : (maskMemory s packet).canRead p width = true := by
  simp only [maskMemory, listHeader]
  iterate 8 apply canRead_write64
  exact writeWords_canRead _ _ _ _ _ _ read

theorem maskMemory_write (s : State) (packet : ByteList) (p : Addr) (width : Nat) :
    (maskMemory s packet).canWrite p width = s.mem.canWrite p width := by
  simp only [maskMemory, listHeader, canWrite_write64, frameMem, writeWords_canWrite]

private theorem within_word_slice {r : Region} (good : r.Valid) (off : Nat)
    (fit : off + 8 ≤ r.bytes) {p : Addr} (h : Within (r.base + BitVec.ofNat 64 off) 8 p) :
    r.Contains p := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ good _ (by omega)

theorem Entry.maskMemory_frame {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (p : Addr) (header : ¬(headerBuffer s).Contains p) (stack : ¬(stackBuffer s).Contains p) :
    (maskMemory s packet).cells p = s.mem.cells p := by
  have st (off : Nat) (fit : off + 8 ≤ 2560) :
      ¬Within ((stackBuffer s).base + BitVec.ofNat 64 off) 8 p :=
    fun inside => stack (within_word_slice entry.stackAccess.valid off fit inside)
  have hdr (off : Nat) (fit : off + 8 ≤ 1064) :
      ¬Within (s.readReg64 .x2 + BitVec.ofNat 64 off) 8 p :=
    fun inside => header (within_word_slice entry.headerAccess.valid off fit inside)
  have w0 : ¬Within (localBase s) 8 p := by rw [local_base_eq]; exact st 1424 (by decide)
  have ws (off : Nat) (fit : off + 8 ≤ 1040) :
      ¬Within (localBase s + BitVec.ofNat 64 off) 8 p := by
    rw [local_base_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact st (1424 + off) (by omega)
  simp only [maskMemory, listHeader, BitVec.add_assoc,
    show 520#64 + 8#64 = 528#64 by decide, show 520#64 + 16#64 = 536#64 by decide]
  rw [write64_outside _ _ _ _ (ws 528 (by decide)), write64_outside _ _ _ _ (ws 520 (by decide)),
    write64_outside _ _ _ _ (ws 536 (by decide)), write64_outside _ _ _ _ (ws 8 (by decide)),
    write64_outside _ _ _ _ w0, write64_outside _ _ _ _ (ws 16 (by decide)),
    write64_outside _ _ _ _ (hdr 8 (by decide))]
  rw [write64_outside _ _ _ _ (show ¬Within (s.readReg64 .x2) 8 p by simpa using hdr 0 (by decide))]
  exact untouched_after_save s (stackRegion_valid _ _ (by have := entry.stackAvailable; omega)) p
    (fun h => stack (save_in_stack _ entry.stackAvailable _ h))

theorem save_slice (s : State) : saveBuffer s = regionSlice (stackBuffer s) 2464 96 := by
  unfold saveBuffer stackBuffer stackRegion regionSlice
  congr 1
  bv_omega

theorem Entry.maskMemory_saved {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (p : Addr) (saved : (saveBuffer s).Contains p) :
    (maskMemory s packet).cells p = (frameMem s 96#64).cells p := by
  have inStack := save_in_stack s entry.stackAvailable p saved
  have st (off : Nat) (fit : off + 8 ≤ 2464) :
      ¬Within ((stackBuffer s).base + BitVec.ofNat 64 off) 8 p := by
    intro hit
    have valid := regionSlice_valid (stackBuffer s) off 8 entry.stackAccess.valid (by change off + 8 ≤ 2560; omega)
    exact regionSlices_disjoint (stackBuffer s) off 8 2464 96 entry.stackAccess.valid fit
      (by change 2560 ≤ 2560; decide) p ⟨within_region valid hit, save_slice s ▸ saved⟩
  have hdr (off : Nat) (fit : off + 8 ≤ 1064) :
      ¬Within (s.readReg64 .x2 + BitVec.ofNat 64 off) 8 p :=
    fun hit => entry.headerStack p ⟨within_word_slice entry.headerAccess.valid off fit hit, inStack⟩
  have w0 : ¬Within (localBase s) 8 p := by rw [local_base_eq]; exact st 1424 (by decide)
  have ws (off : Nat) (fit : off + 8 ≤ 1040) :
      ¬Within (localBase s + BitVec.ofNat 64 off) 8 p := by
    rw [local_base_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact st (1424 + off) (by omega)
  simp only [maskMemory, listHeader, BitVec.add_assoc,
    show 520#64 + 8#64 = 528#64 by decide, show 520#64 + 16#64 = 536#64 by decide]
  rw [write64_outside _ _ _ _ (ws 528 (by decide)), write64_outside _ _ _ _ (ws 520 (by decide)),
    write64_outside _ _ _ _ (ws 536 (by decide)), write64_outside _ _ _ _ (ws 8 (by decide)),
    write64_outside _ _ _ _ w0, write64_outside _ _ _ _ (ws 16 (by decide)), write64_outside _ _ _ _ (hdr 8 (by decide))]
  rw [write64_outside _ _ _ _ (show ¬Within (s.readReg64 .x2) 8 p by simpa using hdr 0 (by decide))]

end Discv5.PacketDecode.ARM64
