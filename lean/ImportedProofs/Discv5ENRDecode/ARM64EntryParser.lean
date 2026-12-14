import ImportedProofs.Discv5ENRDecode.ARM64PublicGates

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Rlp.Layout
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_write codeLoaded_iff)
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192

def parserTable (scratch : Region) : Region :=
  ⟨scratch.base + 480#64, Discv5.RLPDecode.Site.enr.itemsSize⟩

theorem parserTable_fits {scratch : Region} (capacity : 10240 ≤ scratch.bytes) :
    480 + (parserTable scratch).bytes ≤ scratch.bytes := by
  change 10104 ≤ scratch.bytes; omega

theorem parserTable_valid {scratch : Region} (valid : scratch.Valid)
    (capacity : 10240 ≤ scratch.bytes) :
    (parserTable scratch).Valid ∧ (parserTable scratch).base.toNat = scratch.base.toNat + 480 := by
  have fits := parserTable_fits capacity
  change scratch.base.toNat + scratch.bytes ≤ 2^64 at valid
  have sum : scratch.base.toNat + (480#64).toNat < 2^64 := by
    change scratch.base.toNat + 480 < 2^64
    have : 480 + (parserTable scratch).bytes = 10104 := rfl
    omega
  have addr : (parserTable scratch).base.toNat = scratch.base.toNat + 480 :=
    BitVec.toNat_add_of_lt sum
  refine ⟨?_, addr⟩
  change (parserTable scratch).base.toNat + (parserTable scratch).bytes ≤ 2^64
  rw [addr]
  omega

theorem parserTable_contains {scratch : Region} (valid : scratch.Valid)
    (capacity : 10240 ≤ scratch.bytes) {a : BitVec 64} (inside : (parserTable scratch).Contains a) :
    scratch.Contains a :=
  sliceInRegion valid (off := 480) (parserTable_fits capacity) (regionWithin inside)

/-- Permissions of the independently borrowed data ranges. A readable permission
does not imply that a lazy byte can be read before its first store. -/
structure ParserDataMap (scratch out : Region) (m : Memory) : Prop where
  scratchRead : ∀ a, scratch.Contains a → (m.perm a).r = true
  scratchWrite : ∀ a, scratch.Contains a → m.canWrite a 1 = true
  outputRead : ∀ a, out.Contains a → (m.perm a).r = true

/-- Immutable instruction and key-table bytes used before authentication. -/
structure ParserImages (base : BitVec 64) (target : Callee → BitVec 64)
    (scratch out stack : Region) (m : Memory) : Prop where
  keys : KeyTableLoaded base m
  load : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) m
  copy : Discv5.Copy.ARM64.ImageLoaded (target .copy) m
  codeScratch : ∀ i < (program base target).code.length, ¬scratch.Contains (base + BitVec.ofNat 64 i)
  keysApart : ∀ i < keyTable.length, ∀ r ∈ [scratch, out, stack],
    ¬r.Contains (keyTableAddress base + BitVec.ofNat 64 i)
  loadApart : ∀ i < 32, ∀ r ∈ [scratch, out, stack],
    ¬r.Contains (target .loadBE + BitVec.ofNat 64 i)
  copyApart : ∀ i < 48, ∀ r ∈ [scratch, out, stack],
    ¬r.Contains (target .copy + BitVec.ofNat 64 i)
  loadExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64
  returnAligned : ∀ slot : PortSlot, (base + BitVec.ofNat 64 (4 * (slot.callSite + 1))).toNat % 4 = 0
  copyReturn : ¬ Within (target .copy) 48 (base + 0x3a8)

theorem EntryBuffers.parserGrants {base target encoded scratch out stack off wire initial s}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (entered : EnteredCall base target initial s)
    (capacity : 10240 ≤ scratch.bytes) (mapping : ParserDataMap scratch out initial.mem)
    (images : ParserImages base target scratch out stack initial.mem) :
    PairLoan base target encoded (parserTable scratch) out s.sp ∧
    ParserReadFrame base target encoded (parserTable scratch) out s.sp ∧
    ParserGrants base target encoded (parserTable scratch) out s.sp off wire s.mem ∧
    (∀ a, (parserTable scratch).Contains a → s.mem.canWrite a 1 = true) := by
  have table {a : BitVec 64} := parserTable_contains entry.layout.scratchValid capacity (a := a)
  have stackLane {a : BitVec 64} (inside : Within (s.sp + 96#64) 16 a) : stack.Contains a := by
    obtain ⟨i, hi, eq⟩ := inside
    rw [eq, entered.sp, BitVec.add_assoc, ← show BitVec.ofNat 64 96 = 96#64 from rfl, ← BitVec.ofNat_add]
    exact entry.stackLane (by omega)
  have perm (a : BitVec 64) : s.mem.perm a = initial.mem.perm a := by
    rw [entered.memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  have keep (addr : BitVec 64) (width : Nat) :
      s.mem.canWrite addr width = initial.mem.canWrite addr width :=
    canWrite_ofSamePerm perm addr width
  have word (i : Nat) (hi : i + 8 ≤ 112) :
      s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [keep, entered.sp, entry.frameAt, BitVec.add_assoc,
      ← show BitVec.ofNat 64 1856 = 1856#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_write _ stack entry.layout.stackValid entry.stackWrite _ 8
      (by rw [entry.layout.stackWidth]; omega)
  have inputKeep (a : BitVec 64) (h : encoded.Contains a) :
      s.mem.cells a = initial.mem.cells a :=
    entered.outsideStack entry (fun hit => entry.layout.encodedStack _ ⟨h, hit⟩)
  have tableOut (a : BitVec 64) (atTable : (parserTable scratch).Contains a) (atOut : out.Contains a) : False :=
    entry.layout.scratchOutput a ⟨table atTable, atOut⟩
  have tableStack (a : BitVec 64) (atStack : Within (s.sp + 96#64) 16 a)
      (atTable : (parserTable scratch).Contains a) : False :=
    entry.layout.scratchStack a ⟨table atTable, stackLane atStack⟩
  refine ⟨⟨entry.result.1, entry.result.2.1.ge, entry.layout.encodedOutput,
    fun a h => tableOut a h.1 h.2,
    fun a h o => entry.layout.outputStack a ⟨o, stackLane h⟩,
    fun a h e => entry.layout.encodedStack a ⟨e, stackLane h⟩,
    tableStack, entry.outCode, fun i hi h => entry.stackCode i hi (stackLane h),
    fun i hi => images.keysApart i hi out (by simp),
    fun i hi h => images.keysApart i hi stack (by simp) (stackLane h),
    fun i hi => images.loadApart i hi out (by simp),
    fun i hi h => images.loadApart i hi stack (by simp) (stackLane h),
    fun i hi => images.copyApart i hi out (by simp),
    fun i hi h => images.copyApart i hi stack (by simp) (stackLane h),
    images.loadExtent, images.returnAligned, images.copyReturn⟩,
    ⟨fun a h => entry.layout.encodedScratch a ⟨h.1, table h.2⟩,
      fun a h => tableOut a h.2 h.1, tableStack,
      fun i hi h => images.codeScratch i hi (table h),
      fun i hi h => images.keysApart i hi scratch (by simp) (table h),
      fun i hi h => images.loadApart i hi scratch (by simp) (table h),
      fun i hi h => images.copyApart i hi scratch (by simp) (table h)⟩,
    ⟨entry.input.congr (fun a h => by rw [Memory.read8, Memory.read8, inputKeep a h]), ?_,
      fun a h => by rw [perm]; exact mapping.scratchRead a (table h),
      fun a h => by rw [perm]; exact mapping.outputRead a h,
      fun a h => (keep a 1).trans (entry.outputWrite capacity a h),
      fun i hi => by rw [perm]; exact entry.stackRead _ (stackLane ⟨i, by omega, rfl⟩),
      word 96 (by decide), word 104 (by decide), entered.code, ?_, ?_, ?_⟩,
    fun a h => (keep a 1).trans (mapping.scratchWrite a (table h))⟩
  · intro a h
    rw [Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun i hi => by
      have iz : i = 0 := by omega
      simpa [iz] using inputKeep a h)]
    exact entry.inputRead a h
  · exact images.keys.ofCells (fun i hi => entered.outsideStack entry (images.keysApart i hi stack (by simp)))
  · exact loadImage_ofSameCells images.load
      (fun i hi => entered.outsideStack entry (images.loadApart i hi stack (by simp)))
  · exact copyImage_ofSameCells images.copy
      (fun i hi => entered.outsideStack entry (images.copyApart i hi stack (by simp)))


private theorem parserImage_length (base : BitVec 64) :
    (Rlp.ARM64.program base).code.length = Rlp.ARM64.imageBytes := by
  change (Rlp.ARM64.imageWords.toList.flatMap Arm64.Program.wordToBytesLE).length = _
  decide +kernel

def rlpCodeRegion (target : Callee → BitVec 64) : Region :=
  ⟨target .rlpDecode, Rlp.ARM64.imageBytes⟩

def parserPlacement (base : BitVec 64) (target : Callee → BitVec 64)
    (s : State) : Rlp.Baseline.Placement :=
  ⟨rlpCodeRegion target, ⟨s.sp, 0⟩, base + 0x78, ⟨s.sp, 0⟩⟩

def parserAuthority (table : Region) (m : Memory) : Authority where
  readable a := m.canRead a 1 = true ∨ table.Contains a
  writable a := m.canWrite a 1 = true
  executable a := m.perm a = some Arm64.Perm.rx

theorem parserPlacement_ofMap {base target encoded table out off wire s}
    (input : EncodedAt s.mem encoded off wire)
    (tableWidth : 8 ≤ table.bytes)
    (wireRead : ∀ a, encoded.Contains a → s.mem.canRead a 1 = true)
    (tableWrite : ∀ a, table.Contains a → s.mem.canWrite a 1 = true)
    (wireApart : encoded.Disjoint table)
    (image : (Rlp.ARM64.program (target .rlpDecode)).CodeLoaded s.mem)
    (returnOutside : ¬ (rlpCodeRegion target).Contains (base + 0x78))
    (codeOut : (rlpCodeRegion target).Disjoint out)
    (codeTable : (rlpCodeRegion target).Disjoint table) :
    ParserPlacement base target encoded table out off wire (parserPlacement base target s)
      (parserAuthority table s.mem) s := by
  obtain ⟨_, extent, bytes⟩ := codeLoaded_iff.mp image
  have codeValid : (rlpCodeRegion target).Valid := by
    simpa only [rlpCodeRegion, parserImage_length] using extent
  have zero (a : BitVec 64) : ¬ (⟨s.sp, 0⟩ : Region).Contains a := by
    simp [Region.Contains]
  have codeLane (i : Nat) (hi : i < (Rlp.ARM64.program (target .rlpDecode)).code.length) :
      (rlpCodeRegion target).Contains (target .rlpDecode + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ codeValid i (by rwa [parserImage_length] at hi)
  refine ⟨?_, rfl, rfl, image, rfl, rfl, rfl,
    fun i hi h => codeOut _ ⟨codeLane i hi, h⟩,
    fun i hi h => codeTable _ ⟨codeLane i hi, h⟩,
    fun _ h no => h.resolve_right no, fun _ h => h⟩
  have emptyValid : (⟨s.sp, 0⟩ : Region).Valid := by
    simpa [Region.Valid] using s.sp.isLt.le
  refine ⟨codeValid, emptyValid, emptyValid, returnOutside, fun a h => False.elim (zero a h),
    ?_, ?_, ?_, ?_⟩
  · change Separated [rlpCodeRegion target, encoded] [⟨s.sp, 0⟩, table]
    refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
    · exact fun _ _ a h => zero a h.1
    · intro w hw r hr a h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
      rcases hw with rfl | rfl
      · exact zero a h.1
      rcases hr with rfl | rfl
      · exact codeTable a ⟨h.2, h.1⟩
      · exact wireApart a ⟨h.2, h.1⟩
  · intro a h
    obtain ⟨i, hi, eq⟩ := regionWithin h
    rw [eq]
    exact (bytes i (by rwa [parserImage_length])).2.1
  · intro a h
    change ((⟨encoded.base, 24⟩ : Region).Contains a ∨
      (⟨encoded.base + BitVec.ofNat 64 off, 1 * wire.size⟩ : Region).Contains a) ∨
      (⟨table.base, 8⟩ : Region).Contains a ∨ (⟨s.sp, 0⟩ : Region).Contains a at h
    rcases h with (header | payload) | header | empty
    · exact .inl (wireRead a (by
        have lower := input.lower
        have fit := input.fits
        revert header
        simp only [Region.Contains]
        omega))
    · exact .inl (wireRead a (sliceInRegion input.sized.1 input.fits
        (by simpa only [Nat.one_mul] using regionWithin payload)))
    · exact .inr (by
        revert header
        simp only [Region.Contains]
        omega)
    · exact False.elim (zero a empty)
  · intro a h
    change (⟨s.sp, 0⟩ : Region).Contains a ∨ (∃ w ∈ [table], w.Contains a) at h
    rcases h with empty | ⟨w, member, inside⟩
    · exact False.elim (zero a empty)
    · have eq := List.mem_singleton.mp member
      subst w
      exact ⟨.inr inside, tableWrite a inside⟩


structure ParserCalls (base : BitVec 64) (target : Callee → BitVec 64) where
  zeroImm : BitVec 26
  decodeImm : BitVec 26
  seqImm : BitVec 26
  copyImm : BitVec 26
  loadImm : PortSlot → BitVec 26
  zero : target .zero - (base + 0x44) = zeroImm.signExtend 64 <<< 2
  decode : target .rlpDecode - (base + 0x74) = decodeImm.signExtend 64 <<< 2
  seq : target .loadBE - (base + 0x110) = seqImm.signExtend 64 <<< 2
  seqAlign : (base + 0x114#64).toNat % 4 = 0
  copy : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2
  load : ∀ slot : PortSlot,
    target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2

structure ParserCallImages (base : BitVec 64) (target : Callee → BitVec 64)
    (scratch out stack : Region) (m : Memory) : Prop where
  parser : ParserImages base target scratch out stack m
  zero : Discv5.Zero.ARM64.ImageLoaded (target .zero) m
  zeroReturn : ¬ Within (target .zero) 40 (base + 0x48)
  zeroStack : ∀ a, Within (target .zero) 40 a → ¬ stack.Contains a
  zeroOut : ∀ a, Within (target .zero) 40 a → ¬ out.Contains a
  rlp : (Rlp.ARM64.program (target .rlpDecode)).CodeLoaded m
  rlpReturn : ¬ (rlpCodeRegion target).Contains (base + 0x78)
  rlpStack : (rlpCodeRegion target).Disjoint stack
  rlpScratch : (rlpCodeRegion target).Disjoint scratch
  rlpOut : (rlpCodeRegion target).Disjoint out

theorem EntryBuffers.runParser {base target encoded scratch out stack off wire initial s}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (entered : EnteredCall base target initial s)
    (capacity : 10240 ≤ scratch.bytes) (mapping : ParserDataMap scratch out initial.mem)
    (images : ParserCallImages base target scratch out stack initial.mem)
    (calls : ParserCalls base target)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire) :
    PairLoan base target encoded (parserTable scratch) out s.sp ∧
    ∃ returned t, Steps (program base target) s t ∧
      ParserContinuation base target encoded (parserTable scratch) out s.sp off wire returned t ∧
      returned.readReg64 .x19 = encoded.base ∧ returned.readReg64 .x20 = s.readReg64 .x1 ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧
      (∀ a, ¬ out.Contains a → ¬ (parserTable scratch).Contains a → ¬ Within (s.sp + 96#64) 16 a →
        t.mem.cells a = s.mem.cells a) ∧
      (∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8) ∧
      Steps (program base target) s returned ∧ Steps (program base target) returned t ∧
      (∀ a, out.Contains a → returned.mem.canRead a 1 = true) := by
  obtain ⟨loan, frame, grants, tableWrite⟩ := entry.parserGrants entered capacity mapping images.parser
  obtain ⟨tableValid, tableAddr⟩ := parserTable_valid entry.layout.scratchValid capacity
  have tableAlign : (parserTable scratch).base.toNat % 8 = 0 := by
    rw [tableAddr, Nat.add_mod, entry.room.2.1]
  have image : (Rlp.ARM64.program (target .rlpDecode)).CodeLoaded s.mem := by
    obtain ⟨align, extent, checked⟩ := codeLoaded_iff.mp images.rlp
    refine codeLoaded_iff.mpr ⟨align, extent, fun i hi => ?_⟩
    have lane : (rlpCodeRegion target).Contains (target .rlpDecode + BitVec.ofNat 64 i) :=
      Crypto.ARM64.Imported.caller_region_contains_offset (rlpCodeRegion target)
        (by simpa only [rlpCodeRegion, parserImage_length] using extent) i (by rwa [parserImage_length] at hi)
    have same := entered.outsideStack entry (fun h => images.rlpStack _ ⟨lane, h⟩)
    have address : (Rlp.ARM64.program (target .rlpDecode)).base = target .rlpDecode := rfl
    rw [address] at checked ⊢
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using checked i hi
  have placement := parserPlacement_ofMap grants.input (tableWidth := by change 8 ≤ 9624; decide)
    grants.wireRead tableWrite frame.wire image images.rlpReturn images.rlpOut
    (fun a h => images.rlpScratch a ⟨h.1, parserTable_contains entry.layout.scratchValid capacity h.2⟩)
  have scratchPtr := entered.scratchPtr.trans entry.scratchPtr
  have sameScratch (i : Nat) (hi : i < 8) :
      s.mem.cells (scratch.base + BitVec.ofNat 64 i) =
        initial.mem.cells (scratch.base + BitVec.ofNat 64 i) := by
    have belongs := Crypto.ARM64.Imported.caller_region_contains_offset scratch
      entry.layout.scratchValid i (by omega)
    exact entered.outsideStack entry (fun h => entry.layout.scratchStack _ ⟨belongs, h⟩)
  have scratchRead : s.mem.canRead (s.readReg64 .x1) 8 = true := by
    rw [scratchPtr, Discv5.ENREndpoint.ARM64.canRead_same _ _ sameScratch]
    exact entry.scratchHeaderRead
  have enough : 10240 ≤ (s.mem.read64 (s.readReg64 .x1)).toNat := by
    rw [scratchPtr, Discv5.ENREndpoint.ARM64.read64_same _ sameScratch, ← entry.scratchPtr, entry.capacityWord]
    exact capacity
  have zero : Discv5.Zero.ARM64.ImageLoaded (target .zero) s.mem := by
    intro i
    obtain ⟨align, exec, word⟩ := images.zero i
    have same (j : Nat) (hj : j < 4) :
        s.mem.cells (target .zero + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) =
          initial.mem.cells (target .zero + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
      apply entered.outsideStack entry
      apply images.zeroStack
      refine ⟨4 * i.val + j, by have := i.isLt; omega, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same).trans exec,
      (Discv5.ENREndpoint.ARM64.read32_same _ same).trans word⟩
  refine ⟨loan, runAdmittedParser admitted ⟨entered.inputPtr.trans entry.inputPtr,
    by rw [scratchPtr]; rfl, entered.outPtr.trans entry.outPtr⟩ entered.pc entered.running
    (entered.sp ▸ frameBase_aligned initial entry.stackAlign) tableValid tableAlign entry.result.2.1
    rfl scratchRead enough tableWrite loan frame grants placement zero images.zeroReturn images.zeroOut
    calls.zero calls.decode calls.seq calls.seqAlign calls.copy calls.load⟩

end Discv5.ENRDecode.ARM64
