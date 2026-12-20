import ImportedProofs.Secp256k1Sign.RecordDigestPositionARM64
namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Discv5.Hash.ARM64 (CallWords Entry RawCopyEntry KeccakResources DigestRelocations
  keccakImage copyCode native_image_preserved stackOwned sourceRegion digestRegion count digestAddress)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 44000
set_option maxHeartbeats 3600000

def hashText (hash copy keccak p : Address) : Prop :=
  (⟨hash,132⟩ : Region).Contains p ∨ (copyCode copy).Contains p ∨ (keccakImage keccak).Contains p

structure DigestAssets (hash copy sha keccak work : Address) (calls : CallWords) (s : State) : Prop where
  wrapper : (Discv5.Hash.ARM64.program hash calls).CodeLoaded s.mem
  copyValid : (copyCode copy).Valid
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  copyReloc : decode calls.copy = some (.bl (copy - (hash + 72#64)))
  resumeSeparate : ¬Within copy 48 (hash + 76#64)
  keccakCode : (Crypto.Keccak256.ARM64.program keccak).CodeLoaded s.mem
  keccakGrant : Crypto.P256.PointLoad.ARM64.Readable s.mem (keccakImage keccak)
  constants : ∀ i : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS,
    s.mem.read64 (Crypto.Keccak256.wordAddress (keccak + 0x5c0#64) i.val) =
      EthLib.Cryptography.Hash.Keccak.RC[i].toBitVec
  relocations : DigestRelocations hash sha keccak calls
  images : (keccakImage keccak).Disjoint ⟨hash,132⟩
  apart : ∀ q, hashText hash copy keccak q → ¬storage work 2032 96 q

variable {state work base hash copy sha keccak addr : Address} {l : LinkLayout} {x : Input}
    {calls : CallWords} {i s : State}

theorem DigestAssets.port (images : DigestAssets hash copy sha keccak work calls i)
    (kept : RecordBuild.Stable work 2032 96 i.mem s.mem) :
    DigestAssets hash copy sha keccak work calls s := by
  have cells q hit := kept.outside q (images.apart q hit)
  have valid : (⟨hash,132⟩ : Region).Valid := by
    have ok := (codeLoaded_iff.mp images.wrapper).2.1
    rw [Hash.ARM64.wrapper_bytes] at ok
    exact ok
  refine ⟨?_,images.copyValid,?_,images.copyReloc,images.resumeSeparate,?_,
    ⟨images.keccakGrant.valid,fun q hit => kept.readable _ _ (images.keccakGrant.read q hit)⟩,
    ?_,images.relocations,images.images,images.apart⟩
  · apply native_image_preserved images.wrapper
    intro j hj
    rw [Hash.ARM64.wrapper_bytes] at hj
    exact cells _ (.inl (caller_region_contains_offset _ valid j hj))
  · intro k
    obtain ⟨aligned,exec,word⟩ := images.copyLoaded k
    let p := copy + BitVec.ofNat 64 (4 * k.val)
    have same : CellsOnRange s.mem i.mem p 4 := by
      intro j fit
      have hit := caller_region_contains_offset _ images.copyValid (4 * k.val + j)
        (by change 4 * k.val + j < 48;have := k.isLt;omega)
      apply cells
      right;left
      simpa only [p,copyCode,BitVec.ofNat_add,BitVec.add_assoc] using hit
    refine ⟨aligned,(kept.exec _ _).trans exec,?_⟩
    have bits := congrArg (fun data : BitVec 64 => data.setWidth 32)
      (readSized_cells_eq _ _ p .W32 false same)
    have eq : s.mem.read32 p = i.mem.read32 p := by
      simpa [Memory.readSized,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        using bits
    exact eq.trans word
  · apply native_image_preserved images.keccakCode
    intro j hj
    have size : (Crypto.Keccak256.ARM64.program keccak).code.length = 0x5bc := by
      change (Crypto.Keccak256.ARM64.program 0#64).code.length = 0x5bc
      decide +kernel
    rw [size] at hj
    exact cells _ (.inr (.inr (caller_region_contains_offset _ images.keccakGrant.valid j
      (by change j < 0x5c0 + 8 * 24;omega))))
  · intro k
    rw [← images.constants k]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have hit := caller_region_contains_offset _ images.keccakGrant.valid (0x5c0 + 8 * k.val + j.val)
      (by change 0x5c0 + 8 * k.val + j.val < 0x5c0 + 8 * 24;have kk : k.val < 24 := k.isLt;have := j.isLt;omega)
    apply cells
    right;right
    simpa only [Crypto.Keccak256.wordAddress,BitVec.ofNat_add,BitVec.add_assoc] using hit

theorem DigestPosition.entry (pos : DigestPosition l base work x s)
    (room : SignSpace state work 2032) (grants : SignGrant state work addr i)
    (images : DigestAssets (target l base .digest) copy sha keccak work calls i)
    (kept : RecordBuild.Stable work 2032 96 i.mem s.mem) :
    Entry (target l base .digest) copy sha keccak calls s := by
  have assets := images.port kept
  have sub := pos.inside room
  have align : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [pos.top]
    exact beq_iff_eq.mpr (mask_aligned _ room.aligned)
  have limit := content_length pos.fits
  have src : sourceRegion s = ⟨work+1408,(content x).length⟩ := by
    rw [sourceRegion,count,pos.size,pos.src]
  have extent := room.content_slice limit
  have linkAlign : (target l base .digest + 76#64).toNat % 4 = 0 := by
    have a := (codeLoaded_iff.mp assets.wrapper).1
    change (target l base .digest).toNat % 4 = 0 at a
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,a]
    decide
  have low q hit : storage work 2032 96 q := .inl (sub q hit)
  have raw : RawCopyEntry (target l base .digest) copy calls s := by
    refine ⟨⟨?_,align,fun q hit => (kept.writes _ _).trans (grants.lowerWrite.write _ (sub q hit))⟩,
      pos.atPC,pos.live,?_,src.symm ▸ extent.1,?_,?_,assets.copyValid,
      fun q hit => assets.apart q (.inr (.inl hit.1)) (low q hit.2),assets.copyLoaded,
      assets.wrapper,assets.copyReloc,linkAlign,assets.resumeSeparate⟩
    · rw [pos.top];exact Nat.le_trans (by decide : 848 ≤ 2032) room.available
    · rw [count,pos.size];exact limit
    · rw [count,pos.size,pos.src]
      exact kept.readable _ _ (caller_region_read _ _ room.workspace_valid grants.bufferRead.read
        1408 (content x).length (by change 1408 + (content x).length ≤ 2112;omega))
    · rw [src]
      exact fun q hit => room.lower_workspace _ ⟨sub q hit.2,extent.2 q hit.1⟩
  have dst : digestRegion s = messageRegion work := by rw [digestRegion,digestAddress,pos.dst];rfl
  have output q (hit : (digestRegion s).Contains q) : (workspaceRegion work).Contains q :=
    room.message_inside q (dst ▸ hit)
  have upper q (hit : (digestRegion s).Contains q) : storage work 2032 96 q := by
    obtain ⟨j,hj,eq⟩ := contains_offset (output q hit)
    exact .inr ⟨j,by omega,eq⟩
  refine ⟨raw,?_,?_,assets.relocations,assets.images,
    fun q hit => assets.apart _ (.inl hit.1) (low q hit.2),
    fun q hit => assets.apart _ (.inl hit.2) (upper q hit.1)⟩
  · intro zero
    exact False.elim ((by decide : (1#64) ≠ 0#64) (pos.select.symm.trans zero))
  · refine ⟨fun q hit => kept.readable _ _ (grants.lowerRead.read _ (sub q hit)),
      ?_,?_,fun q hit => room.lower_workspace _ ⟨sub q hit.2,output q hit.1⟩,
      fun q hit => assets.apart _ (.inr (.inr hit.2)) (upper q hit.1),
      fun q hit => (kept.writes _ _).trans (grants.bufferWrite.write _ (output q hit)),
      assets.keccakGrant.valid,fun q hit => assets.apart _ (.inr (.inr hit.1)) (low q hit.2),
      assets.keccakGrant.read,assets.keccakCode,assets.constants⟩
    · rw [dst];exact room.message_valid
    · rw [digestAddress,pos.dst];exact room.aligned_buffers.1

end Discv5.RecordBuild.ARM64
