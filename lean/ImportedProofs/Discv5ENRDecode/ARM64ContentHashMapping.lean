import ImportedProofs.Discv5ENRDecode.ARM64DigestMemory

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Discv5.Hash.ARM64 (sourceRegion count selector digestAddress digestRegion stackOwned)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem scratchWordAligned {scratch : Region}
    (valid : scratch.Valid) (capacity : 10240 ≤ scratch.bytes)
    (aligned : scratch.base.toNat % 8 = 0) {off : Nat} (bound : off < 10240) (multiple : off % 8 = 0) :
    (scratch.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  change scratch.base.toNat + scratch.bytes ≤ 2^64 at valid
  have value : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add_of_lt (by rw [value]; omega), value, Nat.add_mod, aligned, multiple]

/-- The signed list occupies its actual reconstructed length, including the RLP header.
    No byte in the gap before the digest buffer is an input to Keccak. -/
theorem AuthenticationMemory.contentHash {base target copy sha keccak calls encoded scratch out stack s rebuilt}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
    (align : scratch.base.toNat % 8 = 0)
    (copied : ContentRebuilt base target s rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target s)).length ≤ 245) :
    (program base target).CodeLoaded rebuilt.mem ∧
      HashCallGrants (target .hash) copy sha keccak calls (contentHashEntry base target rebuilt) := by
  let bytes := rebuiltContent (contentHeaderEntry base target s)
  change bytes.length ≤ 245 at width
  have next := mem.afterRebuild copied (by change bytes.length ≤ 309; omega)
  let call := contentHashEntry base target rebuilt
  have capacity := mem.capacity
  have n : count call = bytes.length := by
    change (rebuilt.readReg64 .x0 - (rebuilt.readReg64 .x20 + 72#64)).toNat = bytes.length
    rw [copied.cursor, contentHeaderOutput, mem.scratchPtr, next.scratchPtr, BitVec.add_comm,
      BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change bytes.length < 2^64; omega)
  have shape : sourceRegion call = regionSlice scratch 72 bytes.length := by
    change (⟨rebuilt.readReg64 .x20 + 72#64, count call⟩ : Region) = _
    rw [next.scratchPtr, n]
    rfl
  have destination : digestAddress call = scratch.base + 440#64 := by
    change rebuilt.readReg64 .x20 + 440#64 = _
    rw [next.scratchPtr]
  have digest : digestRegion call = regionSlice scratch 440 32 := by
    rw [digestRegion, destination]
    rfl
  have borrowed : stackOwned call = regionSlice stack 1008 848 :=
    callerStack_slice (sp := rebuilt.sp) (width := 848) next.stackPtr (by decide)
  have fits : 1008 + 848 ≤ stack.bytes := by rw [mem.layout.stackWidth]; decide
  have sourceIn := regionSlice_inside scratch 72 bytes.length mem.layout.scratchValid (by omega)
  have digestIn := regionSlice_inside scratch 440 32 mem.layout.scratchValid (by omega)
  have stackIn := regionSlice_inside stack 1008 848 mem.layout.stackValid fits
  have input : Readable call.mem (sourceRegion call) := by
    rw [shape]
    change Readable rebuilt.mem _
    rw [copied.memory, contentHeaderOutput, mem.scratchPtr]
    exact mem.scratchMap.readWritten 72 bytes (by omega)
  have room : 848 ≤ call.sp.toNat :=
    Nat.le_trans (by decide) (callerStack_room next.layout.stackValid next.layout.stackWidth next.stackPtr)
  refine ⟨next.caller, hashGrants_ofMap (s := call) rfl copied.live room
    (Discv5.Bucket.ARM64.sp_aligned (s := call) next.aligned) ?_ ?_ ?_ input ?_ ?_
    ?_ ?_ ?_ next.images ?_⟩
  · rw [n]; exact Nat.le_trans width (by decide)
  · change (1#64) ≠ 0#64
    decide
  · rw [destination]
    exact scratchWordAligned mem.layout.scratchValid capacity align (off := 440) (by decide) (by decide)
  · rw [borrowed]; exact next.stackMap.slice fits
  · rw [digest]; exact next.scratchMap.slice (by omega)
  · rw [shape, borrowed]; exact disjoint_subsets mem.layout.scratchStack sourceIn stackIn
  · rw [shape, digest]
    exact regionSlices_disjoint scratch 72 bytes.length 440 32 mem.layout.scratchValid (by omega) (by omega)
  · rw [digest, borrowed]; exact disjoint_subsets mem.layout.scratchStack digestIn stackIn
  · apply mem.stackApart.isolate mem.scratchApart
    · rw [borrowed]; exact stackIn
    · rw [digest]; exact digestIn

end Discv5.ENRDecode.ARM64
