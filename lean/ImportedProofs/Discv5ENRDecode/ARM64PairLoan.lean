import ImportedProofs.Discv5ENRDecode.ARM64PairFieldAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff canRead_write64)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

structure PairLoan (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) : Prop where
  outValid : out.Valid
  outFit : 3208 ≤ out.bytes
  wireApart : encoded.Disjoint out
  tableApart : table.Disjoint out
  stackApart : ∀ a, Within (stack + 96#64) 16 a → ¬ out.Contains a
  wireStack : ∀ a, Within (stack + 96#64) 16 a → ¬ encoded.Contains a
  tableStack : ∀ a, Within (stack + 96#64) 16 a → ¬ table.Contains a
  codeOut : ∀ i < (program base target).code.length, ¬ out.Contains (base + BitVec.ofNat 64 i)
  codeStack : ∀ i < (program base target).code.length, ¬ Within (stack + 96#64) 16 (base + BitVec.ofNat 64 i)
  keysOut : ∀ i < keyTable.length, ¬ out.Contains (keyTableAddress base + BitVec.ofNat 64 i)
  keysStack : ∀ i < keyTable.length, ¬ Within (stack + 96#64) 16 (keyTableAddress base + BitVec.ofNat 64 i)
  loadOut : ∀ i < 32, ¬ out.Contains (target .loadBE + BitVec.ofNat 64 i)
  loadStack : ∀ i < 32, ¬ Within (stack + 96#64) 16 (target .loadBE + BitVec.ofNat 64 i)
  copyOut : ∀ i < 48, ¬ out.Contains (target .copy + BitVec.ofNat 64 i)
  copyStack : ∀ i < 48, ¬ Within (stack + 96#64) 16 (target .copy + BitVec.ofNat 64 i)
  loadExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64
  returnAligned : ∀ slot : PortSlot, (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0
  copyReturn : ¬ Within (target .copy) 48 (base + 0x3a8)

structure PairMemory (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray)
    (rows : Array Record) (m : Memory) : Prop where
  input : EncodedAt m encoded off wire
  items : ItemsAt m.read8 table 24 rows
  wireRead : ∀ a, encoded.Contains a → m.canRead a 1 = true
  tableRead : PublishedTable m table rows
  outputRead : ∀ a, out.Contains a → m.canRead a 1 = true
  outputWrite : ∀ a, out.Contains a → m.canWrite a 1 = true
  savedPerm : ∀ i < 8, (m.perm (stack + 96#64 + BitVec.ofNat 64 i)).r = true
  savedWrite : m.canWrite (stack + 96#64) 8 = true
  caller : (program base target).CodeLoaded m
  keyTable : KeyTableLoaded base m
  loadImage : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) m
  copyImage : Discv5.Copy.ARM64.ImageLoaded (target .copy) m

structure PairMemoryEffect (out : Region) (stack : BitVec 64) (m n : Memory) : Prop where
  cells : ∀ a, ¬ out.Contains a → ¬ Within (stack + 96#64) 16 a → n.cells a = m.cells a
  read : ∀ a width, m.canRead a width = true → n.canRead a width = true
  perm : ∀ a, n.perm a = m.perm a

theorem PairMemoryEffect.trans {out stack m n q} (first : PairMemoryEffect out stack m n)
    (second : PairMemoryEffect out stack n q) : PairMemoryEffect out stack m q :=
  ⟨fun a outside saved => (second.cells a outside saved).trans (first.cells a outside saved),
    fun a width h => second.read a width (first.read a width h),
    fun a => (second.perm a).trans (first.perm a)⟩

theorem pairMemory_after {base target encoded table out stack off wire rows m n}
    (loan : PairLoan base target encoded table out stack)
    (before : PairMemory base target encoded table out stack off wire rows m)
    (effect : PairMemoryEffect out stack m n) :
    PairMemory base target encoded table out stack off wire rows n := by
  have retainWire (a : BitVec 64) (h : encoded.Contains a) : n.read8 a = m.read8 a := by
    simp only [Memory.read8, effect.cells a
      (fun out => loan.wireApart a ⟨h, out⟩) (fun saved => loan.wireStack a saved h)]
  have retainTable (a : BitVec 64) (h : table.Contains a) : n.read8 a = m.read8 a := by
    simp only [Memory.read8, effect.cells a
      (fun out => loan.tableApart a ⟨h, out⟩) (fun saved => loan.tableStack a saved h)]
  refine ⟨before.input.congr retainWire, pairTable_congr before.items retainTable,
    fun a h => effect.read a 1 (before.wireRead a h),
    fun a h => effect.read a 1 (before.tableRead a h),
    fun a h => effect.read a 1 (before.outputRead a h),
    fun a h => (canWrite_ofSamePerm effect.perm a 1).trans (before.outputWrite a h),
    fun i hi => by rw [effect.perm]; exact before.savedPerm i hi,
    (canWrite_ofSamePerm effect.perm _ 8).trans before.savedWrite,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨align, valid, checked⟩ := codeLoaded_iff.mp before.caller
    refine codeLoaded_iff.mpr ⟨align, valid, fun i hi => ?_⟩
    have cell : n.cells ((program base target).base + BitVec.ofNat 64 i) =
        m.cells ((program base target).base + BitVec.ofNat 64 i) :=
      effect.cells _ (loan.codeOut i hi) (loan.codeStack i hi)
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, cell] using checked i hi
  · exact before.keyTable.ofCells (fun i hi => effect.cells _ (loan.keysOut i hi) (loan.keysStack i hi))
  · exact loadImage_ofSameCells before.loadImage
      (fun i hi => effect.cells _ (loan.loadOut i hi) (loan.loadStack i hi))
  · exact copyImage_ofSameCells before.copyImage
      (fun i hi => effect.cells _ (loan.copyOut i hi) (loan.copyStack i hi))

theorem PairMemoryEffect.saveWidth {out : Region} {stack value : BitVec 64} {m : Memory} :
    PairMemoryEffect out stack m (m.write64 (stack + 96#64) value) := by
  refine ⟨?_, fun a n => canRead_write64 _ _ _ a n, ?_⟩
  · intro a _ apart
    exact writeWord_outside m _ _ (fun j hj eq => apart ⟨j, by omega, eq⟩)
  · intro a
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _

theorem PairMemoryEffect.saveSignature {out : Region} {stack value : BitVec 64} {m : Memory} :
    PairMemoryEffect out stack m (m.write64 (stack + 104#64) value) := by
  refine ⟨?_, fun a n => canRead_write64 _ _ _ a n, ?_⟩
  · intro a _ apart
    apply writeWord_outside
    intro j hj eq
    apply apart
    refine ⟨8 + j, by omega, ?_⟩
    rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
    rfl
  · intro a
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _

theorem PairMemoryEffect.writeSequence {out : Region} {stack value : BitVec 64} {m : Memory}
    (valid : out.Valid) (fit : 80 ≤ out.bytes) :
    PairMemoryEffect out stack m (m.write64 (out.base + 72#64) value) := by
  refine ⟨?_, fun a n => canRead_write64 _ _ _ a n, ?_⟩
  · intro a outside _
    apply writeWord_outside
    intro j hj eq
    exact outside (sliceInRegion valid (off := 72) (n := 8) fit ⟨j, hj, eq⟩)
  · intro a
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _

theorem PairMemoryEffect.slot {base : BitVec 64} {s : State} {out : Region} {stack : BitVec 64}
    {off : Nat} (valid : out.Valid) (fit : off + 24 ≤ out.bytes)
    (address : s.readReg64 .x17 = out.base + BitVec.ofNat 64 off) :
    PairMemoryEffect out stack s.mem (pairSlotMemory base s) := by
  have frame := pairSlotMemory_frame base s
  refine ⟨?_, fun _ _ h => pairSlotMemory_canRead h, frame.2⟩
  intro a outside _
  apply frame.1
  intro hit
  exact outside (sliceInRegion valid fit (address ▸ hit))

theorem PairMemoryEffect.continued {base : BitVec 64} {s : State} {out : Region} {stack : BitVec 64}
    {off : Nat} (valid : out.Valid) (fit : off + 24 ≤ out.bytes) (prefixFit : 136 ≤ out.bytes)
    (address : s.readReg64 .x17 = out.base + BitVec.ofNat 64 off)
    (output : s.readReg64 .x21 = out.base) :
    PairMemoryEffect out stack s.mem (pairContinuedMemory base s) := by
  have frame := pairContinuedMemory_frame base s
  refine ⟨?_, fun _ _ h => pairContinuedMemory_canRead h, frame.2⟩
  intro a outside _
  apply frame.1
  · intro hit
    exact outside (sliceInRegion valid fit (address ▸ hit))
  · intro hit
    rw [output, ← BitVec.add_zero out.base] at hit
    exact outside (sliceInRegion valid (off := 0) (n := 136) prefixFit hit)

end Discv5.ENRDecode.ARM64
