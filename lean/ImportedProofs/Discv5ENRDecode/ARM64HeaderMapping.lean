import ImportedProofs.Discv5ENRDecode.ARM64ContentRegion

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RLPHeader.ARM64 (continuation code output result length tag)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure HeaderImageMap (base : BitVec 64) (target : Callee → BitVec 64)
    (stack scratch out : Region) (m : Memory) : Prop where
  loaded : Discv5.RLPHeader.ARM64.ImageLoaded (target .rlpHeader) m
  valid : (⟨target .rlpHeader, 76⟩ : Region).Valid
  stackApart : (⟨target .rlpHeader, 76⟩ : Region).Disjoint stack
  scratchApart : (⟨target .rlpHeader, 76⟩ : Region).Disjoint scratch
  outApart : (⟨target .rlpHeader, 76⟩ : Region).Disjoint out
  linkAlign : (base + 0x444).toNat % 4 = 0
  linkOutside : ¬ (⟨target .rlpHeader, 76⟩ : Region).Contains (base + 0x444)
  linkExec : m.canExec (base + 0x444) 4 = true
  signatureReturn : ¬ Within (target .copy) 48 (base + 0x418)
  contentReturn : ¬ Within (target .copy) 48 (base + 0x450)

theorem HeaderImageMap.move {base target stack scratch out m} {n : Memory}
    (h : HeaderImageMap base target stack scratch out m)
    (perm : ∀ a, n.perm a = m.perm a)
    (cells : ∀ a, ¬ stack.Contains a → ¬ scratch.Contains a → ¬ out.Contains a →
      n.cells a = m.cells a) :
    HeaderImageMap base target stack scratch out n := by
  refine ⟨?_, h.valid, h.stackApart, h.scratchApart, h.outApart, h.linkAlign, h.linkOutside,
    ?_, h.signatureReturn, h.contentReturn⟩
  · intro i
    have data := h.loaded i
    let pc := target .rlpHeader + BitVec.ofNat 64 (4 * i.val)
    have same (j : Nat) (hi : j < 4) : n.cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
      have bound := i.isLt
      unfold pc
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset _ h.valid (4 * i.val + j)
        (by change 4 * i.val + j < 76; omega)
      exact cells _ (fun hit => h.stackApart _ ⟨inside, hit⟩) (fun hit => h.scratchApart _ ⟨inside, hit⟩)
        (fun hit => h.outApart _ ⟨inside, hit⟩)
    exact ⟨data.1, (canExec_ofSameCells pc 4 same).trans data.2.1,
      (Discv5.ENREndpoint.ARM64.read32_same pc same).trans data.2.2⟩
  · simpa only [Memory.canExec, Memory.allPerm, perm] using h.linkExec

theorem SignatureSource.headerEntry {base target sha keccak calls encoded scratch out stack table off wire rows s}
    (src : SignatureSource encoded table off wire rows s)
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (images : HeaderImageMap base target stack scratch out s.mem) (live : s.status = .Running) :
    Discv5.RLPHeader.ARM64.Entry (contentHeaderEntry base target s) := by
  let e := contentHeaderEntry base target s
  have geo := src.geometry base target
  have valid : Discv5.RLPHeader.ValidBase (tag e) := Or.inr geo.listTag
  have extent : (output e).size ≤ 9 := by
    have bounded : Discv5.LogDistance.bitLength (length e) ≤ 64 :=
      Discv5.LogDistance.bitLength_bound _ _
    change (Discv5.RLPHeader.reference (length e) (tag e)).length ≤ 9
    simp only [Discv5.RLPHeader.reference, Discv5.RLPHeader.payload, List.length_cons]
    split
    · decide
    · simp only [Discv5.StoreBE.encode_length, Discv5.RLPHeader.lengthBytes]
      omega
  have capacity := mem.capacity
  have room := mem.layout.scratchValid
  change scratch.base.toNat + scratch.bytes ≤ 2 ^ 64 at room
  have dst : (output e).base = scratch.base + 72#64 := geo.destination.trans (by rw [mem.scratchPtr]; rfl)
  have start : (output e).base.toNat = scratch.base.toNat + 72 := by
    rw [dst]
    exact BitVec.toNat_add_of_lt (by change scratch.base.toNat + 72 < 2^64; omega)
  have bound : (output e).base.toNat + (output e).size < 2^64 := by omega
  refine ⟨live, images.loaded, valid, bound.le, bound, images.valid, ?_, ?_, mem.aligned,
    images.linkAlign, images.linkOutside, images.linkExec⟩
  · intro a codeHit outputHit
    apply images.scratchApart a
    refine ⟨codeHit, ?_⟩
    change (output e).base.toNat ≤ a.toNat ∧ a.toNat < (output e).base.toNat + (output e).size at outputHit
    change scratch.base.toNat ≤ a.toNat ∧ a.toNat < scratch.base.toNat + scratch.bytes
    omega
  · intro i hi
    change i < (output e).size at hi
    change s.mem.canWrite ((output e).base + BitVec.ofNat 64 i) 1 = true
    rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mem.scratchMap.write _ (caller_region_contains_offset _ mem.layout.scratchValid _ (by omega))

theorem SignatureSource.contentGrants {base target sha keccak calls encoded scratch out stack table off wire rows s}
    (src : SignatureSource encoded table off wire rows s)
    (mem : AuthenticationMemory base target (target .copy) sha keccak calls encoded scratch out stack s)
    (images : HeaderImageMap base target stack scratch out s.mem) (live : s.status = .Running) :
    ContentCopyGrants base target s := by
  have count := src.shape.2.1.1
  have root := pairTableRow src.memory.items src.memory.tableRead (i := 0) (by omega)
  refine ⟨mem.caller, Discv5.Bucket.ARM64.sp_aligned mem.aligned, src.slot, src.signatureRead, ?_, ?_,
    src.headerEntry mem images live, src.contentRegion mem images.contentReturn⟩
  · rw [src.tableReg]; exact root.readable ⟨1, by decide⟩
  · rw [src.tableReg]; exact root.readable ⟨2, by decide⟩

end Discv5.ENRDecode.ARM64
