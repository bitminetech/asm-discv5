import ImportedProofs.Discv5ENRDecode.ARM64HashMapping

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (callerImage)
open Discv5.Hash.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A writable mapping becomes a readable value once its bytes have been stored. -/
theorem MutableMapping.published {m : Memory} {r : Region} (mapped : MutableMapping m r)
    (written : ∀ i < r.bytes, m.isLazyFree (r.base + BitVec.ofNat 64 i) = false) :
    Readable m r := by
  refine ⟨mapped.valid, fun a h => ?_⟩
  have eager : m.isLazyFree a = false := by
    obtain ⟨i, hi, rfl⟩ := regionWithin h
    exact written i hi
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, mapped.read a h, eager]

structure HashImagesApart (base copy sha keccak : BitVec 64) (r : Region) : Prop where
  copying : (copyCode copy).Disjoint r
  wrapper : (⟨base, 132⟩ : Region).Disjoint r
  shaCode : (callerImage sha).Disjoint r
  keccakCode : (keccakImage keccak).Disjoint r

theorem HashImagesApart.isolate {base copy sha keccak : BitVec 64} {r q : Region} {s : State}
    (first : HashImagesApart base copy sha keccak r)
    (second : HashImagesApart base copy sha keccak q)
    (onStack : ∀ a, (stackOwned s).Contains a → r.Contains a)
    (onDigest : ∀ a, (digestRegion s).Contains a → q.Contains a) :
    HashImageIsolation base copy sha keccak s :=
  ⟨fun a h => first.copying a ⟨h.1, onStack a h.2⟩,
   fun a h => second.copying a ⟨h.1, onDigest a h.2⟩,
   fun a h => first.wrapper a ⟨h.1, onStack a h.2⟩,
   fun a h => second.wrapper a ⟨h.1, onDigest a h.2⟩,
   fun a h => first.shaCode a ⟨h.1, onStack a h.2⟩,
   fun a h => second.shaCode a ⟨h.1, onDigest a h.2⟩,
   fun a h => first.keccakCode a ⟨h.1, onStack a h.2⟩,
   fun a h => second.keccakCode a ⟨h.1, onDigest a h.2⟩⟩

/-- The point hash consumes only the 64 published coordinates in scratch. -/
theorem pointHashGrants_ofMap {base : BitVec 64} {target : Callee → BitVec 64} {encoded scratch out stack : Region} {s : State}
    {copy sha keccak : BitVec 64} {calls : CallWords}
    (layout : CallerLayout encoded scratch out stack)
    (running : s.status = .Running)
    (scratchPtr : s.readReg64 .x20 = scratch.base) (outPtr : s.readReg64 .x21 = out.base)
    (stackPtr : s.sp = stack.base + 1856#64) (aligned : s.sp.toNat % 16 = 0)
    (capacity : 10240 ≤ scratch.bytes) (size : out.bytes = 3208)
    (address : out.base.toNat % 8 = 0)
    (stackMap : MutableMapping s.mem stack) (scratchMap : MutableMapping s.mem scratch)
    (outMap : MutableMapping s.mem out)
    (point : ∀ i < 64, s.mem.isLazyFree (scratch.base + 376#64 + BitVec.ofNat 64 i) = false)
    (images : HashImageMap (target .hash) copy sha keccak calls s.mem)
    (stackApart : HashImagesApart (target .hash) copy sha keccak stack)
    (outApart : HashImagesApart (target .hash) copy sha keccak out) :
    HashCallGrants (target .hash) copy sha keccak calls (pointHashEntry base target s) := by
  let call := pointHashEntry base target s
  have shape : sourceRegion call = regionSlice scratch 376 64 := by
    change (⟨s.readReg64 .x20 + 376#64, 64⟩ : Region) = _
    rw [scratchPtr]
    rfl
  have destination : digestAddress call = out.base := outPtr
  have digest : digestRegion call = regionSlice out 0 32 := by
    simp only [digestRegion, destination, regionSlice, BitVec.add_zero]
  have borrowed : stackOwned call = regionSlice stack 1008 848 :=
    callerStack_slice (sp := s.sp) (width := 848) stackPtr (by decide)
  have fits : 1008 + 848 ≤ stack.bytes := by rw [layout.stackWidth]; decide
  have sourceIn := regionSlice_inside scratch 376 64 layout.scratchValid (by omega)
  have digestIn := regionSlice_inside out 0 32 outMap.valid (by omega)
  have stackIn := regionSlice_inside stack 1008 848 layout.stackValid fits
  have separation : HashImageIsolation (target .hash) copy sha keccak call := by
    apply stackApart.isolate outApart
    · rw [borrowed]; exact stackIn
    · rw [digest]; exact digestIn
  have input : Readable call.mem (sourceRegion call) := by
    rw [shape]
    exact (scratchMap.slice (off := 376) (len := 64) (by omega)).published point
  have room : 848 ≤ call.sp.toNat :=
    Nat.le_trans (by decide) (callerStack_room layout.stackValid layout.stackWidth stackPtr)
  refine hashGrants_ofMap (s := call) rfl running room
    (Discv5.Bucket.ARM64.sp_aligned (s := call) aligned) (by change 64 ≤ 304; decide) ?_ ?_ input ?_ ?_
    ?_ ?_ ?_ images separation
  · change (1#64) ≠ 0#64
    decide
  · rw [destination]; exact address
  · rw [borrowed]; exact stackMap.slice fits
  · rw [digest]; exact outMap.slice (by omega)
  · rw [shape, borrowed]; exact disjoint_subsets layout.scratchStack sourceIn stackIn
  · rw [shape, digest]; exact disjoint_subsets layout.scratchOutput sourceIn digestIn
  · rw [digest, borrowed]; exact disjoint_subsets layout.outputStack digestIn stackIn

end Discv5.ENRDecode.ARM64
