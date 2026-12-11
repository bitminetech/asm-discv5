import ImportedProofs.Discv5SendWhoareyouARM64.LocalFrame
import ImportedProofs.Discv5SendWhoareyouARM64.CopySchedule

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.AES128CTR.ARM64
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_inside)
open Discv5.Copy.ARM64 (Within source destination size)

set_option maxRecDepth 8192

def scope (s : State) (copy ctr send : Address) (calls : CallWords) : BorrowScope where
  shared p := Within (program calls s.pc).base (program calls s.pc).code.length p ∨ Within copy 48 p ∨
    (∃ routine : CtrRoutine, (⟨routine.address ctr, 4 * routine.bytes.length⟩ : Region).Contains p) ∨
    (⟨literalAddress ctr, literals.size⟩ : Region).Contains p ∨
    (∃ r ∈ sendCode send, r.Contains p) ∨ (slot s).Contains p
  exclusive p := (stack s).Contains p ∨ (scratch s).Contains p ∨ (actionBuffer s).Contains p

theorem aes_scope {s : State} {copy ctr send : Address} {calls : CallWords} {challenge : Challenge} {mid : Boundaries}
    (entry : PrefixEntry s copy ctr send calls challenge) (args : HeaderArguments s mid.afterHeader) :
    (∀ p, (wrapperScope ctr (mid.mask ctr) 72 72).protected p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, (wrapperScope ctr (mid.mask ctr) 72 72).exclusive p → (scope s copy ctr send calls).exclusive p) := by
  let m := mid.mask ctr
  have details := mask_args mid.afterHeader (CtrRoutine.wrapper.address ctr)
  change m.pc = _ ∧ m.status = _ ∧ m.sp = _ ∧ m.mem = _ ∧ _ ∧ m.readReg64 .x0 = _ ∧
    m.readReg64 .x1 = _ ∧ m.readReg64 .x2 = _ ∧ m.readReg64 .x3 = _ at details
  obtain ⟨_, _, sp, _, _, key, counter, input, output⟩ := details
  have localStack : wrapperStackRegion m = regionSlice (stack s) 0 1424 := by
    unfold wrapperStackRegion stack
    change (⟨m.sp - 1424#64, 1424⟩ : Region) = _
    rw [sp, args.sp, BitVec.sub_sub, stackRegion_slice s.sp 1520 0 1424 (by decide)]
    rfl
  have inputRegion : wrapperInputRegion m 72 = regionSlice (scratch s) 11016 72 := by
    unfold wrapperInputRegion
    rw [input, args.inputPtr]
    rfl
  have outputRegion : wrapperOutputRegion m 72 = regionSlice (scratch s) 11096 72 := by
    unfold wrapperOutputRegion
    rw [output, args.outputPtr]
    change Region.mk (s.readReg64 .x0 + 11016#64 + 80#64) 72 =
      Region.mk (s.readReg64 .x0 + 11096#64) 72
    rw [BitVec.add_assoc]
    rfl
  have keyRegion : wrapperKeyRegion m = regionSlice (slot s) 0 16 := by
    unfold wrapperKeyRegion
    rw [key, args.slotPtr]
    change Region.mk (s.readReg64 .x1) 16 = Region.mk (s.readReg64 .x1 + 0#64) 16
    rw [BitVec.add_zero]
  have counterRegion : wrapperCounterRegion m = regionSlice (slot s) 72 16 := by
    unfold wrapperCounterRegion
    rw [counter, args.slotPtr]
    rfl
  have exclusive (p) (h : (wrapperScope ctr m 72 72).exclusive p) : (scope s copy ctr send calls).exclusive p := by
    change (wrapperStackRegion m).Contains p ∨ (wrapperOutputRegion m 72).Contains p at h
    rw [localStack, outputRegion] at h
    rcases h with stackBytes | outBytes
    · exact .inl (regionSlice_inside _ _ _ (stackRegion_valid _ _ entry.stackLoan.available) (by change 0 + 1424 ≤ 1520; decide) p stackBytes)
    · exact .inr (.inl (regionSlice_inside _ _ _ entry.scratchLoan.valid (by change 11096 + 72 ≤ 65536; decide) p outBytes))
  refine ⟨?_, exclusive⟩
  rintro p (held | held)
  · change (wrapperKeyRegion m).Contains p ∨ (wrapperCounterRegion m).Contains p ∨
      (wrapperInputRegion m 72).Contains p ∨ _ ∨ _ at held
    rw [keyRegion, counterRegion, inputRegion] at held
    rcases held with key | counter | input | aes | literals
    · exact .inl (.inr (.inr (.inr (.inr (.inr (regionSlice_inside _ _ _ entry.challengeLoan.valid (by change 0 + 16 ≤ 136; decide) p key))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (regionSlice_inside _ _ _ entry.challengeLoan.valid (by change 72 + 16 ≤ 136; decide) p counter))))))
    · exact .inr (.inr (.inl (regionSlice_inside _ _ _ entry.scratchLoan.valid (by change 11016 + 72 ≤ 65536; decide) p input)))
    · exact .inl (.inr (.inr (.inl aes)))
    · exact .inl (.inr (.inr (.inr (.inl literals))))
  · exact .inr (exclusive p held)

theorem copy_header_scope {s : State} {copy ctr send : Address} {calls : CallWords} {challenge : Challenge}
    (entry : PrefixEntry s copy ctr send calls challenge) :
    let c := called (headerPrepared s) copy
    (∀ p, Within c.pc 48 p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (source c) (size c) p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (destination c) (size c) p → (scope s copy ctr send calls).exclusive p) := by
  let c := called (headerPrepared s) copy
  have args := header_args s copy
  change c.pc = _ ∧ _ ∧ _ ∧ _ ∧ destination c = _ ∧ source c = _ ∧ size c = _ ∧ _ at args
  obtain ⟨pc, _, _, _, dst, src, count, _⟩ := args
  refine ⟨fun p h => .inl (.inr (.inl (pc ▸ h))), ?_, ?_⟩
  · intro p h
    rw [src, count] at h
    obtain ⟨i, hi, rfl⟩ := h
    have inside := caller_region_contains_offset (slot s) entry.challengeLoan.valid (88 + i) (by
      change 88 + i < 136
      omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact .inl (.inr (.inr (.inr (.inr (.inr inside)))))
  · intro p h
    rw [dst, count, maskInput, BitVec.add_assoc] at h
    exact .inr (.inl (scratch_span s entry.scratchLoan (offset := 11040) (by decide) p h))

theorem copy_iv_scope {s : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {mid : Boundaries} {trace : Transcript} (scratchLoan : ScratchLoan s)
    (challengeLoan : ChallengeLoan s challenge) (facts : PhaseFacts s ctr challenge trace mid) :
    let c := called (ivPrepared mid.afterMask) copy
    (∀ p, Within c.pc 48 p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (source c) (size c) p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (destination c) (size c) p → (scope s copy ctr send calls).exclusive p) := by
  let c := called (ivPrepared mid.afterMask) copy
  have args := iv_args mid.afterMask copy
  change c.pc = _ ∧ _ ∧ _ ∧ _ ∧ destination c = _ ∧ source c = _ ∧ size c = _ ∧ _ at args
  obtain ⟨pc, _, _, _, dst, src, count, _⟩ := args
  refine ⟨fun p h => .inl (.inr (.inl (pc ▸ h))), ?_, ?_⟩
  · intro p h
    rw [src, count, facts.mask.slotPtr] at h
    obtain ⟨i, hi, rfl⟩ := h
    have inside := caller_region_contains_offset (slot s) challengeLoan.valid (72 + i) (by
      change 72 + i < 136
      omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    exact .inl (.inr (.inr (.inr (.inr (.inr inside)))))
  · intro p h
    rw [dst, count, facts.mask.scratchPtr, packetList, BitVec.add_assoc] at h
    exact .inr (.inl (scratch_span s scratchLoan (offset := 6800) (by decide) p h))

theorem copy_packet_scope {s t : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {mid : Boundaries} {trace : Transcript} {actual : Nat} (scratchLoan : ScratchLoan s)
    (ran : Executes s t copy ctr send calls trace mid) (admitted : CallsAdmitted s copy send actual mid)
    (facts : PhaseFacts s ctr challenge trace mid) :
    let c := called (maskedPrepared mid.afterIV) copy
    (∀ p, Within c.pc 48 p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (source c) (size c) p → (scope s copy ctr send calls).protected p) ∧
    (∀ p, Within (destination c) (size c) p → (scope s copy ctr send calls).exclusive p) := by
  let iv := called (ivPrepared mid.afterMask) copy
  let c := called (maskedPrepared mid.afterIV) copy
  have ivArgs := iv_args mid.afterMask copy
  change iv.pc = _ ∧ _ ∧ _ ∧ _ ∧ destination iv = _ ∧ _ ∧ size iv = _ ∧ _ ∧ _ ∧ _ ∧
    iv.readReg64 .x21 = _ ∧ _ at ivArgs
  obtain ⟨_, _, _, _, ivDst, _, ivCount, _, _, _, ivMask, _⟩ := ivArgs
  have copyChecked := _root_.ARM64.discv5_copy.equal
  have ivFinal := (copyChecked.reference iv mid.afterIV trace.ivCopy admitted.iv ran.ivCopy).1
  have abi := (copyChecked.abi iv mid.afterIV trace.ivCopy admitted.iv ran.ivCopy).2
  have ptr : mid.afterIV.readReg64 .x21 = maskOutput (s.readReg64 .x0) :=
    (copy_kept iv mid.afterIV abi (r := 21#5) (by decide)).trans (ivMask.trans facts.mask.maskPtr)
  have args := masked_args mid.afterIV copy
  change c.pc = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ destination c = _ ∧ source c = _ ∧ size c = _ ∧ _ at args
  obtain ⟨pc, _, _, _, _, dst, src, count, _⟩ := args
  refine ⟨fun p h => .inl (.inr (.inl (pc ▸ h))), ?_, ?_⟩
  · intro p h
    rw [src, count, ptr, maskOutput, maskInput] at h
    simp only [BitVec.add_assoc] at h
    exact .inr (.inr (.inl (scratch_span s scratchLoan (offset := 11120) (by decide) p h)))
  · intro p h
    rw [dst, count, ivFinal, ivDst, ivCount, facts.mask.scratchPtr, packetList] at h
    simp only [BitVec.add_assoc] at h
    exact .inr (.inl (scratch_span s scratchLoan (offset := 6816) (by decide) p h))

end Discv5.SendWhoareyou.ARM64
