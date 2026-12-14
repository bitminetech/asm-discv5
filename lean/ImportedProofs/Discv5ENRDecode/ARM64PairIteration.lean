import ImportedProofs.Discv5ENRDecode.ARM64PairSelect
import ImportedProofs.Discv5ENRDecode.ARM64PairPrepare
import ImportedProofs.Discv5ENRDecode.ARM64PairContinue

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure PairValueSetup (s t : State) : Prop where
  memory : t.mem = s.mem.write64 (s.sp + 96#64) (pairKeyWidth s)
  stack : t.sp = s.sp
  key : t.readReg64 .x14 = pairKeyAddress s
  width : t.readReg64 .x15 = pairKeyWidth s
  previous : t.readReg64 .x26 = pairKeyAddress s
  row : t.readReg64 .x12 = pairNextValueRow s
  output : t.readReg64 .x17 = pairOutputAddress s
  regs : ∀ r : BitVec 5, 19 ≤ r.toNat → r ≠ 26#5 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

structure PairIterationAccess (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop where
  key : (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat →
    PairKeyAccess (pairBoundary base s)
  aligned : s.spAligned = true
  savedWidth : s.mem.canWrite (s.sp + 96#64) 8 = true
  widthSeparate : ∀ i < (program base target).code.length, ∀ j < 8,
    base + BitVec.ofNat 64 i ≠ s.sp + 96#64 + BitVec.ofNat 64 j
  publish : (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat →
    pairValuePresent s → ∀ t, PairValueSetup s t → PairContinueAccess base target t

inductive PairIterationResult (base : BitVec 64) (s : State) : State → Prop where
  | exhausted (t : State) :
      (s.readReg64 .x24).toNat ≤ (s.readReg64 .x25).toNat →
      t = pairBoundary base s → PairIterationResult base s t
  | keyRejected (t : State) :
      (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat →
      ¬ pairKeyAccepted s → t.pc = base + 0x494 →
      t.mem = s.mem → t.sp = s.sp → t.status = .Running → t.readReg64 .x0 = 4 →
      PairIterationResult base s t
  | valueMissing (t : State) :
      (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat →
      pairKeyAccepted s → ¬ pairValuePresent s → t.pc = base + 0x494 →
      t.mem = s.mem.write64 (s.sp + 96#64) (pairKeyWidth s) → t.sp = s.sp →
      t.status = .Running → t.readReg64 .x0 = 4 → PairIterationResult base s t
  | valueProcessed (prepared t : State) :
      (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat →
      pairKeyAccepted s → pairValuePresent s → PairValueSetup s prepared →
      PairContinueResult base prepared t → PairIterationResult base s t

theorem pairIteration {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26}
    (pc : s.pc = base + 0x12c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (status : s.readReg64 .x0 = 4)
    (access : PairIterationAccess base target s)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t, Steps (program base target) s t ∧ PairIterationResult base s t := by
  let gate := pairBoundary base s
  have enter : Steps (program base target) s gate := pairBoundary_steps pc live loaded
  by_cases done : (s.readReg64 .x24).toNat ≤ (s.readReg64 .x25).toNat
  · exact ⟨gate, enter, .exhausted gate done rfl⟩
  · have gatePC : gate.pc = base + 0x134 := by simp only [gate, pairBoundary, if_neg done, State.setPC]
    obtain ⟨key, select, keyPC, keyLive, keySP, keyMem, keyData, keyRegs⟩ :=
      selectOrderedPairKey (base := base) (target := target) (s := gate) gatePC live loaded
        (access.key (Nat.lt_of_not_le done))
    have same : pairKeyAccepted gate ↔ pairKeyAccepted s := Iff.rfl
    have keyPath := appendSteps enter select
    by_cases valid : pairKeyAccepted s
    · have start : key.pc = base + 0x198 := by simpa only [if_pos (same.mpr valid)] using keyPC
      have data := keyData (same.mpr valid)
      have keyWidth : key.readReg64 .x15 = pairKeyWidth s := data.2
      have keyAddress : key.readReg64 .x14 = pairKeyAddress s := data.1
      have keyLoaded : (program base target).CodeLoaded key.mem := keyMem.symm ▸ loaded
      have keyAligned : key.spAligned = true := by simpa only [State.spAligned, keySP] using access.aligned
      have keyWrite : key.mem.canWrite (key.sp + 96#64) 8 = true := by simpa only [keyMem, keySP] using access.savedWidth
      have separate : ∀ i < (program base target).code.length, ∀ j < 8,
          base + BitVec.ofNat 64 i ≠ key.sp + 96#64 + BitVec.ofNat 64 j := by
        simpa only [keySP] using access.widthSeparate
      obtain ⟨prepared, prep, prepPC, prepLive, prepSP, prepMem, prepRegs, prepPrev, prepData⟩ :=
        preparePairValue (base := base) (target := target) (s := key)
          start keyLive keyLoaded keyAligned keyWrite separate
      have memory : prepared.mem = s.mem.write64 (s.sp + 96#64) (pairKeyWidth s) := by
        rw [prepMem]
        change key.mem.write64 (key.sp + 96#64) (key.readReg64 .x15) = _
        rw [keyMem, keySP, keyWidth]
        rfl
      have stack : prepared.sp = s.sp := prepSP.trans keySP
      have codeKey : key.readReg64 .x0 = 4 := (keyRegs 0#5 (Or.inl rfl)).trans status
      have code : prepared.readReg64 .x0 = 4 :=
        (prepRegs 0#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans codeKey
      have present : pairValuePresent key ↔ pairValuePresent s := by
        have x27 := keyRegs 27#5 (Or.inr (by decide))
        have x25 := keyRegs 25#5 (Or.inr (by decide))
        have x24 := keyRegs 24#5 (Or.inr (by decide))
        simp only [pairValuePresent, x27, x25, x24]
        rfl
      by_cases existsValue : pairValuePresent s
      · have atSlot : prepared.pc = base + 0x1c8 := by
          simpa only [if_pos (present.mpr existsValue)] using prepPC
        have proj := prepData (present.mpr existsValue)
        have setup : PairValueSetup s prepared := by
          refine ⟨memory, stack, ?_, ?_, prepPrev.trans keyAddress, ?_, ?_, ?_⟩
          · exact (prepRegs 14#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyAddress
          · exact (prepRegs 15#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyWidth
          · have x23 := keyRegs 23#5 (Or.inr (by decide))
            have x25 := keyRegs 25#5 (Or.inr (by decide))
            rw [proj.1, x23, x25]
            rfl
          · have x21 := keyRegs 21#5 (Or.inr (by decide))
            have x27 := keyRegs 27#5 (Or.inr (by decide))
            rw [proj.2, pairOutputAddress, x21, x27]
            rfl
          · intro r ge n26
            have n9 : r ≠ 9#5 := fun h => by rw [h] at ge; contradiction
            have n12 : r ≠ 12#5 := fun h => by rw [h] at ge; contradiction
            have n13 : r ≠ 13#5 := fun h => by rw [h] at ge; contradiction
            have n17 : r ≠ 17#5 := fun h => by rw [h] at ge; contradiction
            exact (prepRegs r n9 n12 n13 n17 n26).trans (keyRegs r (Or.inr ge))
        have prepLoaded : (program base target).CodeLoaded prepared.mem := by
          rw [memory]
          exact loadedAfterWordStore loaded access.widthSeparate
        obtain ⟨t, run, result⟩ := continuePair atSlot prepLive prepLoaded code (access.publish (Nat.lt_of_not_le done) existsValue prepared setup) copyDisp loadDisp
        exact ⟨t, appendSteps (appendSteps keyPath prep) run, .valueProcessed prepared t (Nat.lt_of_not_le done) valid existsValue setup result⟩
      · have reject : prepared.pc = base + 0x494 := by
          simpa only [if_neg (fun h => existsValue (present.mp h))] using prepPC
        exact ⟨prepared, appendSteps keyPath prep,
          .valueMissing prepared (Nat.lt_of_not_le done) valid existsValue reject memory stack prepLive code⟩
    · have reject : key.pc = base + 0x494 := by
        simpa only [if_neg (fun h => valid (same.mp h))] using keyPC
      exact ⟨key, keyPath, .keyRejected key (Nat.lt_of_not_le done) valid reject keyMem keySP keyLive ((keyRegs 0#5 (Or.inl rfl)).trans status)⟩

end Discv5.ENRDecode.ARM64
