import ImportedProofs.Discv5ENRDecode.ARM64ParsedPrefix
import ImportedProofs.Discv5ENRDecode.ARM64WriteCoverage

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff canRead_write64 caller_region_contains_offset)
open Discv5.Zero.ARM64 (Within fill fill_outside)
open Rlp.Layout Rlp.Reference

structure ParserReadFrame (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) : Prop where
  wire : encoded.Disjoint table
  output : out.Disjoint table
  stackApart : ∀ a, Within (stack + 96#64) 16 a → ¬ table.Contains a
  caller : ∀ i < (program base target).code.length, ¬ table.Contains (base + BitVec.ofNat 64 i)
  keyTable : ∀ i < Image.keyTable.length, ¬ table.Contains (keyTableAddress base + BitVec.ofNat 64 i)
  load : ∀ i < 32, ¬ table.Contains (target .loadBE + BitVec.ofNat 64 i)
  copy : ∀ i < 48, ¬ table.Contains (target .copy + BitVec.ofNat 64 i)

structure ParserGrants (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray) (m : Memory) : Prop where
  input : EncodedAt m encoded off wire
  wireRead : ∀ a, encoded.Contains a → m.canRead a 1 = true
  tablePerm : ∀ a, table.Contains a → (m.perm a).r = true
  outputPerm : ∀ a, out.Contains a → (m.perm a).r = true
  outputWrite : ∀ a, out.Contains a → m.canWrite a 1 = true
  savedPerm : ∀ i < 8, (m.perm (stack + 96#64 + BitVec.ofNat 64 i)).r = true
  savedWrite : m.canWrite (stack + 96#64) 8 = true
  sigWrite : m.canWrite (stack + 104#64) 8 = true
  caller : (program base target).CodeLoaded m
  keyTable : KeyTableLoaded base m
  loadImage : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) m
  copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) m

theorem parserGrants_afterInitialization {base target encoded table out stack off wire m}
    (loan : PairLoan base target encoded table out stack)
    (frame : ParserReadFrame base target encoded table out stack)
    (grants : ParserGrants base target encoded table out stack off wire m)
    (valid : table.Valid) (fit : 8 ≤ table.bytes) :
    ParserGrants base target encoded table out stack off wire
      ((fill m out.base 3208).write64 table.base 9624) := by
  let n := (fill m out.base 3208).write64 table.base 9624
  change ParserGrants base target encoded table out stack off wire n
  have cells (a : BitVec 64) (outNo : ¬ out.Contains a) (tableNo : ¬ table.Contains a) :
      n.cells a = m.cells a := by
    have notSlot : ∀ j < 8, a ≠ table.base + BitVec.ofNat 64 j := by
      intro j hj eq
      exact tableNo (eq.symm ▸ caller_region_contains_offset table valid j (by omega))
    have notOut : ¬ Within out.base 3208 a := by
      intro hit
      rw [← BitVec.add_zero out.base] at hit
      exact outNo (sliceInRegion loan.outValid (off := 0) (n := 3208) loan.outFit hit)
    exact (writeWord_outside _ _ _ notSlot).trans (fill_outside m out.base a notOut)
  have keepRead (addr : BitVec 64) (count : Nat) (ready : m.canRead addr count = true) :
      n.canRead addr count = true := by
    apply canRead_write64
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ ready
  have keepWrite (addr : BitVec 64) (count : Nat) :
      n.canWrite addr count = m.canWrite addr count := by
    apply canWrite_ofSamePerm
    intro a
    change ((fill m out.base 3208).write64 table.base 9624).perm a = _
    rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
      Discv5.Zero.ARM64.fill_perm]
  refine ⟨grants.input.congr (fun a h => by
      simp only [Memory.read8, cells a (fun o => loan.wireApart a ⟨h, o⟩) (fun t => frame.wire a ⟨h, t⟩)]),
    fun a h => keepRead a 1 (grants.wireRead a h),
    fun a h => by
      change (((fill m out.base 3208).write64 table.base 9624).perm a).r = true
      rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
        Discv5.Zero.ARM64.fill_perm]
      exact grants.tablePerm a h,
    fun a h => by
      change (((fill m out.base 3208).write64 table.base 9624).perm a).r = true
      rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
        Discv5.Zero.ARM64.fill_perm]
      exact grants.outputPerm a h,
    fun a h => (keepWrite a 1).trans (grants.outputWrite a h),
    fun i hi => by
      change (((fill m out.base 3208).write64 table.base 9624).perm _).r = true
      rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm,
        Discv5.Zero.ARM64.fill_perm]
      exact grants.savedPerm i hi,
    (keepWrite _ 8).trans grants.savedWrite,
    (keepWrite _ 8).trans grants.sigWrite, ?_, ?_, ?_, ?_⟩
  · obtain ⟨align, extent, checked⟩ := codeLoaded_iff.mp grants.caller
    refine codeLoaded_iff.mpr ⟨align, extent, fun i hi => ?_⟩
    have same : n.cells ((program base target).base + BitVec.ofNat 64 i) =
        m.cells ((program base target).base + BitVec.ofNat 64 i) :=
      cells _ (loan.codeOut i hi) (frame.caller i hi)
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using checked i hi
  · exact grants.keyTable.ofCells (fun i hi => cells _ (loan.keysOut i hi) (frame.keyTable i hi))
  · exact loadImage_ofSameCells grants.loadImage (fun i hi => cells _ (loan.loadOut i hi) (frame.load i hi))
  · exact copyImage_ofSameCells grants.copyImage (fun i hi => cells _ (loan.copyOut i hi) (frame.copy i hi))

theorem parserOutput_readable {m : Memory} {out table : Region}
    (extent : out.bytes = 3208) (permission : ∀ a, out.Contains a → (m.perm a).r = true) :
    ∀ a, out.Contains a → ((fill m out.base 3208).write64 table.base 9624).canRead a 1 = true := by
  intro a inside
  have r := permission a inside
  change out.base.toNat ≤ a.toNat ∧ a.toNat < out.base.toNat + out.bytes at inside
  let i := a.toNat - out.base.toNat
  have bound := a.isLt
  have fit : i < 2^64 := by unfold i; omega
  have sum : out.base.toNat + i < 2^64 := by unfold i; omega
  have address : a = out.base + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] using sum),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    unfold i
    omega
  rw [address] at r ⊢
  apply canRead_write64
  exact writtenByte_readable (data := List.replicate 3208 (0#8))
    (by simpa only [List.length_replicate] using (show i < 3208 by unfold i; omega)) r

theorem pairMemory_afterParser {base target encoded table out stack off wire rows m n}
    (frame : ParserReadFrame base target encoded table out stack)
    (cells : ∀ a, ¬ table.Contains a → n.cells a = m.cells a)
    (reads : ∀ a width, m.canRead a width = true → n.canRead a width = true)
    (input : EncodedAt m encoded off wire)
    (items : ItemsAt n.read8 table 24 rows)
    (wireRead : ∀ a, encoded.Contains a → m.canRead a 1 = true)
    (tableRead : PublishedTable n table rows)
    (outputRead : ∀ a, out.Contains a → m.canRead a 1 = true)
    (outputWrite : ∀ a, out.Contains a → m.canWrite a 1 = true)
    (savedPerm : ∀ i < 8, (m.perm (stack + 96#64 + BitVec.ofNat 64 i)).r = true)
    (savedWrite : m.canWrite (stack + 96#64) 8 = true)
    (caller : (program base target).CodeLoaded m)
    (keyTable : KeyTableLoaded base m)
    (loadImage : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) m)
    (copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) m) :
    PairMemory base target encoded table out stack off wire rows n := by
  have outputCells (a : BitVec 64) (h : out.Contains a) : n.cells a = m.cells a :=
    cells a (fun c => frame.output a ⟨h, c⟩)
  refine ⟨input.congr (fun a h => by simp only [Memory.read8, cells a (fun c => frame.wire a ⟨h, c⟩)]),
    items, fun a h => reads a 1 (wireRead a h), tableRead,
    fun a h => reads a 1 (outputRead a h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a inside
    simpa only [Memory.canWrite, Memory.allPerm, Memory.perm, outputCells a inside] using outputWrite a inside
  · intro i hi
    simpa only [Memory.perm, cells _ (frame.stackApart _ ⟨i, by omega, rfl⟩)] using savedPerm i hi
  · have same (j : Nat) (hj : j < 8) :
        n.cells (stack + 96#64 + BitVec.ofNat 64 j) = m.cells (stack + 96#64 + BitVec.ofNat 64 j) :=
      cells _ (frame.stackApart _ ⟨j, by omega, rfl⟩)
    unfold Memory.canWrite at savedWrite ⊢
    simpa only [Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same] using savedWrite
  · obtain ⟨align, valid, image⟩ := codeLoaded_iff.mp caller
    refine codeLoaded_iff.mpr ⟨align, valid, fun i hi => ?_⟩
    have keep : n.cells ((program base target).base + BitVec.ofNat 64 i) =
        m.cells ((program base target).base + BitVec.ofNat 64 i) := cells _ (frame.caller i hi)
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, keep] using image i hi
  · exact keyTable.ofCells (fun i hi => cells _ (frame.keyTable i hi))
  · exact loadImage_ofSameCells loadImage (fun i hi => cells _ (frame.load i hi))
  · exact copyImage_ofSameCells copyImage (fun i hi => cells _ (frame.copy i hi))

end Discv5.ENRDecode.ARM64
