import ImportedProofs.Discv5ENRDecode.ARM64BadLength
import ImportedProofs.Discv5ENRDecode.ARM64CallerReturn

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Rlp.Layout
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Discv5.Zero.ARM64 (Within fill fill_outside)
open Discv5.Bucket.ARM64 (savedBytes saved_length)

structure EntryBuffers (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded scratch out stack : Region) (off : Nat) (wire : ByteArray) (s : State) : Prop where
  layout : CallerLayout encoded scratch out stack
  input : EncodedAt s.mem encoded off wire
  room : Sized s.mem.read8 scratch
  result : out.Valid ∧ out.bytes = 3208 ∧ out.base.toNat % 8 = 0
  inputPtr : s.readReg64 .x0 = encoded.base
  scratchPtr : s.readReg64 .x1 = scratch.base
  outPtr : s.readReg64 .x2 = out.base
  stackPtr : s.sp = stack.base + 1968#64
  stackAlign : s.sp.toNat % 16 = 0
  stackRead : ∀ a, stack.Contains a → (s.mem.perm a).r = true
  stackWrite : ∀ a, stack.Contains a → s.mem.canWrite a 1 = true
  inputRead : ∀ a, encoded.Contains a → s.mem.canRead a 1 = true
  scratchHeaderRead : s.mem.canRead scratch.base 8 = true
  outputWrite : 10240 ≤ scratch.bytes → ∀ a, out.Contains a → s.mem.canWrite a 1 = true
  code : (program base target).CodeLoaded s.mem
  running : s.status = .Running
  pc : s.pc = base
  stackCode : ∀ i < (program base target).code.length, ¬ stack.Contains (base + BitVec.ofNat 64 i)
  outCode : ∀ i < (program base target).code.length, ¬ out.Contains (base + BitVec.ofNat 64 i)

theorem EntryBuffers.frameAt {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s) :
    frameBase s = stack.base + 1856#64 := by
  rw [frameBase, entry.stackPtr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem EntryBuffers.stackLane {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s) {i : Nat} (hi : i < 112) :
    stack.Contains (frameBase s + BitVec.ofNat 64 i) := by
  rw [entry.frameAt, BitVec.add_assoc, ← show BitVec.ofNat 64 1856 = 1856#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_contains_offset stack entry.layout.stackValid _ (by rw [entry.layout.stackWidth]; omega)

theorem EntryBuffers.stackWordWrite {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s)
    (i : Nat) (fit : i + 8 ≤ 96) :
    s.mem.canWrite (frameBase s + BitVec.ofNat 64 i) 8 = true := by
  rw [entry.frameAt, BitVec.add_assoc, ← show BitVec.ofNat 64 1856 = 1856#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_write _ stack entry.layout.stackValid entry.stackWrite _ 8 (by
    rw [entry.layout.stackWidth]
    omega)

theorem EntryBuffers.codeApartSaved {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s) :
    ∀ i < (program base target).code.length, ∀ j < 96,
      base + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j := by
  intro i hi j hj equal
  exact entry.stackCode i hi (equal.symm ▸ entry.stackLane (by omega : j < 112))

theorem EntryBuffers.capacityWord {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s) :
    (s.mem.read64 (s.readReg64 .x1)).toNat = scratch.bytes := by
  have word := entry.room.2.2.2
  have width : scratch.bytes < 2 ^ 64 := word.1
  have value : s.mem.read64 scratch.base = BitVec.ofNat 64 scratch.bytes := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read_word_at word
  rw [entry.scratchPtr, value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]

theorem EntryBuffers.shortCapacity {base target encoded scratch out stack off wire s}
    (entry : EntryBuffers base target encoded scratch out stack off wire s) (short : scratch.bytes < 10240) :
    ∃ final, Steps (program base target) s final ∧
      AuthenticationReturn s final (outcomeStatus (reference scratch.bytes wire)) ∧
      (∀ a, ¬ stack.Contains a → final.mem.cells a = s.mem.cells a) := by
  have apartScratch : ∀ i < 8, ∀ j < 96,
      s.readReg64 .x1 + BitVec.ofNat 64 i ≠ frameBase s + BitVec.ofNat 64 j := by
    intro i hi j hj same
    rw [entry.scratchPtr] at same
    have belongs := caller_region_contains_offset scratch entry.layout.scratchValid i (by
      have := entry.room.2.2.1
      omega)
    exact entry.layout.scratchStack (frameBase s + BitVec.ofNat 64 j)
      ⟨same ▸ belongs, entry.stackLane (by omega)⟩
  have read : s.mem.canRead (s.readReg64 .x1) 8 = true := by rw [entry.scratchPtr]; exact entry.scratchHeaderRead
  obtain ⟨final, path, link, sp, live, status, cells, regs⟩ := shortScratch entry.pc entry.running entry.code
    entry.stackAlign entry.stackWordWrite (fun i hi => entry.stackRead _ (entry.stackLane (by omega)))
    entry.codeApartSaved apartScratch read (by rwa [entry.capacityWord])
  unfold reference referenceUsing
  rw [if_pos short]
  refine ⟨final, path, ⟨link, sp, live, status, regs⟩, ?_⟩
  intro a outside
  rw [cells]
  apply Discv5.Copy.ARM64.writeBytes_outside
  rintro ⟨i, hi, same⟩
  rw [saved_length] at hi
  exact outside (same.symm ▸ entry.stackLane (by omega : i < 112))


structure EnteredCall (base : BitVec 64) (target : Callee → BitVec 64) (initial s : State) : Prop where
  path : Steps (program base target) initial s
  pc : s.pc = base + 0x1c
  sp : s.sp = frameBase initial
  running : s.status = .Running
  memory : s.mem = initial.mem.writeBytes (frameBase initial) (savedBytes initial 6)
  code : (program base target).CodeLoaded s.mem
  inputPtr : s.readReg64 .x0 = initial.readReg64 .x0
  scratchPtr : s.readReg64 .x1 = initial.readReg64 .x1
  outPtr : s.readReg64 .x2 = initial.readReg64 .x2
  frame : SavedReturnFrame initial s

theorem EntryBuffers.enter {base target encoded scratch out stack off wire initial}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial) :
    ∃ s, EnteredCall base target initial s := by
  obtain ⟨s, path, pc, sp, live, mem, loaded, x0, x1, x2⟩ :=
    saveFrame entry.pc entry.running entry.code entry.stackAlign entry.stackWordWrite entry.codeApartSaved
  have saved := savedReturnFrame_afterPrologue sp entry.stackAlign mem
    (fun i hi => entry.stackRead _ (entry.stackLane (by omega)))
  exact ⟨s, ⟨path, pc, sp, live, mem, loaded, x0, x1, x2, saved⟩⟩

theorem EnteredCall.outsideStack {base target encoded scratch out stack off wire initial s}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (entered : EnteredCall base target initial s) {a : BitVec 64} (outside : ¬ stack.Contains a) :
    s.mem.cells a = initial.mem.cells a := by
  rw [entered.memory]
  apply Discv5.Copy.ARM64.writeBytes_outside
  rintro ⟨i, hi, same⟩
  rw [saved_length] at hi
  exact outside (same.symm ▸ entry.stackLane (by omega : i < 112))

theorem EntryBuffers.badRecordLength {base target encoded scratch out stack off wire initial}
    {imm : BitVec 26}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (enough : 10240 ≤ scratch.bytes) (length : wire.size = 0 ∨ 300 < wire.size)
    (zero : Discv5.Zero.ARM64.ImageLoaded (target .zero) initial.mem)
    (zeroRet : ZeroLink base target)
    (zeroStack : ∀ a, Within (target .zero) 40 a → ¬ stack.Contains a)
    (zeroOut : ∀ a, Within (target .zero) 40 a → ¬ out.Contains a)
    (disp : target .zero - (base + 0x44) = imm.signExtend 64 <<< 2) :
    reference scratch.bytes wire = .invalidRecord ∧
    ∃ final, Steps (program base target) initial final ∧
      AuthenticationReturn initial final (outcomeStatus (reference scratch.bytes wire)) ∧
      final.mem = fill (initial.mem.writeBytes (frameBase initial) (savedBytes initial 6)) out.base 3208 ∧
      (∀ a, ¬ stack.Contains a → ¬ out.Contains a → final.mem.cells a = initial.mem.cells a) := by
  obtain ⟨s, entered⟩ := entry.enter
  have inputPtr := entered.inputPtr.trans entry.inputPtr
  have scratchPtr := entered.scratchPtr.trans entry.scratchPtr
  have outPtr := entered.outPtr.trans entry.outPtr
  have outIn {a : BitVec 64} (inside : Within (s.readReg64 .x2) 3208 a) : out.Contains a := by
    rw [outPtr, ← BitVec.add_zero out.base] at inside
    exact sliceInRegion entry.result.1 (off := 0) entry.result.2.1.ge inside
  have sameWord (address : BitVec 64) (keeps : ∀ i < 8, ¬ stack.Contains (address + BitVec.ofNat 64 i)) :
      s.mem.read64 address = initial.mem.read64 address :=
    Discv5.ENREndpoint.ARM64.read64_same address (fun i hi => entered.outsideStack entry (keeps i hi))
  have scratchSeparate (i : Nat) (hi : i < 8) : ¬ stack.Contains (scratch.base + BitVec.ofNat 64 i) := by
    intro hit
    have belongs := caller_region_contains_offset scratch entry.layout.scratchValid i (by
      have := entry.room.2.2.1
      omega)
    exact entry.layout.scratchStack _ ⟨belongs, hit⟩
  have countLane (i : Nat) (hi : i < 8) :
      encoded.Contains (encoded.base + 16 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset encoded entry.input.sized.1 _ (by
      have := entry.input.fits
      have := entry.input.lower
      omega)
  have countSeparate (i : Nat) (hi : i < 8) :
      ¬ stack.Contains (encoded.base + 16 + BitVec.ofNat 64 i) :=
    fun hit => entry.layout.encodedStack _ ⟨countLane i hi, hit⟩
  have cap : (s.mem.read64 (s.readReg64 .x1)).toNat = scratch.bytes := by
    rw [scratchPtr, sameWord _ scratchSeparate, ← entry.scratchPtr, entry.capacityWord]
  have count : (s.mem.read64 (s.readReg64 .x0 + 16)).toNat = wire.size := by
    rw [inputPtr, sameWord _ countSeparate]
    change (initial.mem.read64 (encoded.base + 16#64)).toNat = wire.size
    rw [read_word_at entry.input.countWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show wire.size < 2^64 from entry.input.countWord.1)]
  have scratchReadable : s.mem.canRead (s.readReg64 .x1) 8 = true := by
    rw [scratchPtr, Discv5.ENREndpoint.ARM64.canRead_same _ _
      (fun i hi => entered.outsideStack entry (scratchSeparate i hi))]
    exact entry.scratchHeaderRead
  have countReadable : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true := by
    rw [inputPtr, Discv5.ENREndpoint.ARM64.canRead_same _ _
      (fun i hi => entered.outsideStack entry (countSeparate i hi))]
    exact caller_region_read initial.mem encoded entry.input.sized.1 entry.inputRead 16 8
      (by have := entry.input.fits; have := entry.input.lower; omega)
  have outWritable : s.mem.canWrite (s.readReg64 .x2) 3208 = true := by
    rw [outPtr, entered.memory, Memory.canWrite, Discv5.Copy.ARM64.writeBytes_allPerm]
    simpa only [Memory.canWrite, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_write initial.mem out entry.result.1 (entry.outputWrite enough) 0 3208 entry.result.2.1.ge
  have zeroImage : Discv5.Zero.ARM64.ImageLoaded (target .zero) s.mem := by
    intro i
    obtain ⟨align, exec, word⟩ := zero i
    have same (j : Nat) (hj : j < 4) :
        s.mem.cells (target .zero + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) =
          initial.mem.cells (target .zero + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
      apply entered.outsideStack entry
      apply zeroStack
      refine ⟨4 * i.val + j, by have := i.isLt; omega, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same).trans exec,
      (Discv5.ENREndpoint.ARM64.read32_same _ same).trans word⟩
  obtain ⟨final, path, link, sp, live, status, memory, regs⟩ := badLength entered.path entered.pc
    entered.running entered.code entered.memory entered.sp entry.stackAlign entered.frame.readable
    (fun i hi inside => entry.layout.outputStack _ ⟨outIn inside, entered.sp.symm ▸ entry.stackLane (by omega)⟩)
    scratchReadable (by rwa [cap]) countReadable (by dsimp only; rwa [count]) outWritable
    zeroImage zeroRet (by rw [outPtr, ← entry.result.2.1]; exact entry.result.1)
    (fun a inside output => zeroOut a inside (outIn output))
    (fun i hi hit => entry.outCode i hi (outIn hit))
    (fun i hi hit => entry.layout.encodedOutput _ ⟨(by simpa only [inputPtr] using countLane i hi), outIn hit⟩)
    disp
  have rejected : reference scratch.bytes wire = .invalidRecord := by
    unfold reference referenceUsing
    rw [if_neg (Nat.not_lt.mpr enough)]
    have error : ∃ why, EthLib.Networking.Enr.decode wire = .error why := by
      rcases length with empty | tooBig
      · have noInput : wire = ByteArray.empty := by
          apply ByteArray.ext
          apply Array.ext
          · exact empty
          · intro i hi _
            change i < wire.size at hi
            omega
        subst wire
        exact ⟨_, rfl⟩
      · unfold EthLib.Networking.Enr.decode
        have over : EthLib.Networking.Enr.MAX_RECORD_SIZE < wire.size := tooBig
        rw [if_pos over]
        exact ⟨_, rfl⟩
    obtain ⟨why, failure⟩ := error
    rw [failure]
    rfl
  refine ⟨rejected, ?_⟩
  rw [rejected]
  rw [outPtr] at memory
  refine ⟨final, path, ⟨link, sp, live, status, regs⟩, memory, ?_⟩
  intro a outsideStack outsideOut
  rw [memory]
  have apart : ¬ Within out.base 3208 a := fun hit =>
    outsideOut (outIn (outPtr.symm ▸ hit))
  exact (fill_outside _ _ _ apart).trans (by rw [← entered.memory]; exact entered.outsideStack entry outsideStack)

end Discv5.ENRDecode.ARM64
