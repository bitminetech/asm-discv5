import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMapping

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read callerImage program_code_length)
open Discv5.Zero.ARM64 (Within)
open Discv5.Hash.ARM64
open EthLib.Cryptography.Hash.Keccak (ROUNDS RC)
open Crypto.Keccak256 (wordAddress)

set_option maxRecDepth 8192

structure HashImageMap (base copy sha keccak : BitVec 64) (calls : CallWords) (m : Memory) : Prop where
  copyValid : (copyCode copy).Valid
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy m
  wrapperValid : (⟨base, 132⟩ : Region).Valid
  wrapperLoaded : (program base calls).CodeLoaded m
  copyReloc : decode calls.copy = some (.bl (copy - (base + 72#64)))
  resumeAligned : (base + 76#64).toNat % 4 = 0
  resumeSeparate : ¬ Within copy 48 (base + 76#64)
  shaValid : (callerImage sha).Valid
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded m
  keccakRead : Readable m (keccakImage keccak)
  keccakLoaded : (Crypto.Keccak256.ARM64.program keccak).CodeLoaded m
  keccakConstants : ∀ i : Fin ROUNDS,
    m.read64 (wordAddress (keccak + 0x5c0#64) i.val) = RC[i].toBitVec
  relocations : DigestRelocations base sha keccak calls
  wrapperKeccak : (keccakImage keccak).Disjoint ⟨base, 132⟩

structure HashImageIsolation (base copy sha keccak : BitVec 64) (s : State) : Prop where
  copyStack : (copyCode copy).Disjoint (stackOwned s)
  copyDigest : (copyCode copy).Disjoint (digestRegion s)
  wrapperStack : (⟨base, 132⟩ : Region).Disjoint (stackOwned s)
  wrapperDigest : (⟨base, 132⟩ : Region).Disjoint (digestRegion s)
  shaStack : (callerImage sha).Disjoint (stackOwned s)
  shaDigest : (callerImage sha).Disjoint (digestRegion s)
  keccakStack : (keccakImage keccak).Disjoint (stackOwned s)
  keccakDigest : (keccakImage keccak).Disjoint (digestRegion s)

private theorem keccakCode_fits (keccak : BitVec 64) :
    (Crypto.Keccak256.ARM64.program keccak).code.length ≤ (keccakImage keccak).bytes := by
  change (Crypto.Keccak256.ARM64.program 0#64).code.length ≤ 0x5c0 + 8 * ROUNDS
  decide +kernel

/-- The hash's stack and digest are writable grants. The original-memory
replay establishes when their contents become readable. -/
theorem hashGrants_ofMap {base copy sha keccak : BitVec 64} {calls : CallWords} {s : State}
    (pc : s.pc = base) (running : s.status = .Running) (reserved : 848 ≤ s.sp.toNat)
    (spAlign : s.spAligned = true) (limit : count s ≤ Discv5.Hash.capacity) (chosen : selector s ≠ 0#64)
    (digestAlign : (digestAddress s).toNat % 8 = 0)
    (input : Readable s.mem (sourceRegion s))
    (stack : MutableMapping s.mem (stackOwned s)) (digest : MutableMapping s.mem (digestRegion s))
    (sourceStack : (sourceRegion s).Disjoint (stackOwned s))
    (sourceDigest : (sourceRegion s).Disjoint (digestRegion s))
    (digestStack : (digestRegion s).Disjoint (stackOwned s))
    (immutable : HashImageMap base copy sha keccak calls s.mem)
    (separated : HashImageIsolation base copy sha keccak s) :
    HashCallGrants base copy sha keccak calls s := by
  let paint := markMutable (stackOwned s) (digestRegion s)
  let staged := eagerOn paint s.mem
  have clear {r : Region} (stack : r.Disjoint (stackOwned s)) (digest : r.Disjoint (digestRegion s))
      {a : BitVec 64} (h : r.Contains a) : paint a = false :=
    markMutable_clear (fun x => stack a ⟨h, x⟩) (fun x => digest a ⟨h, x⟩)
  have writable := stack.staged (paint := paint) (fun _ h => markMutable_true.mpr (.inl h))
  have source := Readable.staged input (fun _ h => clear sourceStack sourceDigest h)
  have sourceRead : staged.canRead (s.readReg64 .x0) (count s) = true := by
    simpa only [sourceRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read staged _ source.valid source.bytes 0 (count s) (by simp [sourceRegion])
  have keccakRead := Readable.staged immutable.keccakRead (fun _ h => clear separated.keccakStack separated.keccakDigest h)
  have copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy staged :=
    copyImage_ofSameCells immutable.copyLoaded (fun i hi => eagerOn_cells (.inl (clear
      separated.copyStack separated.copyDigest (caller_region_contains_offset _ immutable.copyValid i hi))))
  have wrapperLoaded := codeLoaded_staged (paint := paint) immutable.wrapperLoaded (fun i hi => clear
    separated.wrapperStack separated.wrapperDigest
    (caller_region_contains_offset _ immutable.wrapperValid i (by rwa [wrapper_bytes] at hi)))
  have shaLoaded := codeLoaded_staged (paint := paint) immutable.shaLoaded (fun i hi => clear
    separated.shaStack separated.shaDigest
    (caller_region_contains_offset _ immutable.shaValid i (by rwa [program_code_length] at hi)))
  have keccakLoaded := codeLoaded_staged (paint := paint) immutable.keccakLoaded (fun i hi => clear
    separated.keccakStack separated.keccakDigest (caller_region_contains_offset _ immutable.keccakRead.valid i
      (Nat.lt_of_lt_of_le hi (keccakCode_fits keccak))))
  have canWrite (a : BitVec 64) (h : (digestRegion s).Contains a) :
      staged.canWrite a 1 = true := (eagerOn_canWrite _ _ _ _).trans (digest.write a h)
  have word (a : BitVec 64) : staged.read64 a = s.mem.read64 a := by
    simp [staged, Memory.read64]
  exact ⟨chosen, paint, fun _ => False, fun _ h => h.elim, fun _ => markMutable_clear,
    ⟨⟨⟨reserved, spAlign, writable.writes⟩, pc, running, limit, source.valid, sourceRead,
      sourceStack, immutable.copyValid, separated.copyStack, copyLoaded, wrapperLoaded,
      immutable.copyReloc, immutable.resumeAligned, immutable.resumeSeparate⟩,
    ⟨writable.bytes, digest.valid, digestAlign, digestStack,
      fun a h => separated.shaDigest a ⟨h.2, h.1⟩, canWrite, immutable.shaValid, separated.shaStack, shaLoaded⟩,
    ⟨writable.bytes, digest.valid, digestAlign, digestStack,
      fun a h => separated.keccakDigest a ⟨h.2, h.1⟩, canWrite, keccakRead.valid,
      separated.keccakStack, keccakRead.bytes, keccakLoaded,
      fun i => (word _).trans (immutable.keccakConstants i)⟩,
    immutable.relocations, immutable.wrapperKeccak, separated.wrapperStack,
    fun a h => separated.wrapperDigest a ⟨h.2, h.1⟩⟩,
    fun a h selected => by simp only [clear sourceStack sourceDigest h, Bool.false_eq_true] at selected⟩

end Discv5.ENRDecode.ARM64
