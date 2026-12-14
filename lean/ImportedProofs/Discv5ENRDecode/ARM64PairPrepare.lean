import ImportedProofs.Discv5ENRDecode.ARM64PairAddress
import ImportedProofs.Discv5ENRDecode.ARM64PrepareRLP

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def pairValuePresent (s : State) : Prop :=
  (s.readReg64 .x27).toNat < 128 ∧
    (s.readReg64 .x25 + 1#64).toNat < (s.readReg64 .x24).toNat

instance (s : State) : Decidable (pairValuePresent s) := by
  unfold pairValuePresent
  infer_instance

theorem preparePairValue {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x198) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (write : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.sp + 96#64 + BitVec.ofNat 64 j) :
    ∃ out, Steps (program base target) s out ∧
      out.pc = (base + if pairValuePresent s then 0x1c8 else 0x494) ∧
      out.status = .Running ∧ out.sp = s.sp ∧ out.mem = (pairKeptKey s).mem ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 17#5 → r ≠ 26#5 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.readReg64 .x26 = s.readReg64 .x14 ∧
      (pairValuePresent s →
        out.readReg64 .x12 = s.readReg64 .x23 + ((s.readReg64 .x25 + 1#64) <<< 5) ∧
        out.readReg64 .x17 = pairOutputAddress s) := by
  let a := (pairKeptKey s).setPC (base + 0x1a0)
  let b := pairRoom base a
  let c := pairValueGate base b
  let d := pairAddresses base c
  have storedKey : Steps (program base target) s a := pairKeepKey pc live loaded aligned write
  have image : (program base target).CodeLoaded a.mem := loadedAfterWordStore loaded apart
  have room : Steps (program base target) a b :=
    pairRoom_steps (base := base) (target := target) (s := a) rfl live image
  have bPC : b.pc = (base + if 128 ≤ (s.readReg64 .x27).toNat then 0x494 else 0x1a8) := by
    simp (config := {decide := true}) [b, pairRoom, a, pairKeptKey, Reg.x26, Reg.x27]
  have cPC : c.pc = (base + if (s.readReg64 .x24).toNat ≤ (s.readReg64 .x25 + 1#64).toNat
      then 0x494 else 0x1b4) := by
    simp (config := {decide := true}) [c, pairValueGate, b, pairRoom, a, pairKeptKey,
      Reg.x24, Reg.x25, Reg.x26, Reg.x13]
  have bKept (r : BitVec 5) (n26 : r ≠ 26#5) :
      b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [b, pairRoom, a, pairKeptKey, State.setMem, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n26]
  have bPrev : b.readReg64 .x26 = s.readReg64 .x14 := by
    simp [b, pairRoom, a, pairKeptKey, Reg.x26]
  have cKept (r : BitVec 5) (n13 : r ≠ 13#5) :
      c.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
    simp [c, pairValueGate, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, n13]
  have cIndex : c.readReg64 .x13 = s.readReg64 .x25 + 1#64 := by
    have x25 := bKept 25#5 (by decide)
    simpa [c, pairValueGate, Reg.x13, Reg.x25] using congrArg (· + 1#64) x25
  by_cases enough : (s.readReg64 .x27).toNat < 128
  · have bNext : b.pc = base + 0x1a8 := by simpa [Nat.not_le_of_gt enough] using bPC
    have value : Steps (program base target) b c :=
      pairValueGate_steps (base := base) (target := target) (s := b) bNext live image
    by_cases present : (s.readReg64 .x25 + 1#64).toNat < (s.readReg64 .x24).toNat
    · have cNext : c.pc = base + 0x1b4 := cPC.trans (congrArg (base + ·) (if_neg (Nat.not_le_of_gt present)))
      have addr : Steps (program base target) c d :=
        pairAddresses_steps (base := base) (target := target) (s := c) cNext live image
      have dPrev : d.readReg64 .x26 = c.readReg64 .x26 := by
        simp (config := {decide := true}) [d, pairAddresses, Reg.x9, Reg.x12, Reg.x17, Reg.x26]
      have row : d.readReg64 .x12 = pairValueRow c := by
        simp (config := {decide := true}) [d, pairAddresses, Reg.x9, Reg.x12, Reg.x17]
      have dst : d.readReg64 .x17 = pairOutputAddress c := by simp [d, pairAddresses, Reg.x17]
      have at23 := (cKept 23#5 (by decide)).trans (bKept 23#5 (by decide))
      have at21 := (cKept 21#5 (by decide)).trans (bKept 21#5 (by decide))
      have at27 := (cKept 27#5 (by decide)).trans (bKept 27#5 (by decide))
      refine ⟨d, appendSteps (appendSteps (appendSteps storedKey room) value) addr,
        by rw [if_pos (show pairValuePresent s from ⟨enough, present⟩)]; rfl,
        live, rfl, rfl, ?_, dPrev.trans ((cKept 26#5 (by decide)).trans bPrev), ?_⟩
      · intro r n9 n12 n13 n17 n26
        have keep : d.readReg64 (.gpr r) = c.readReg64 (.gpr r) := by
          simp [d, pairAddresses, State.setPC, State.readReg64, State.writeReg64, RegFile.read,
            RegFile.write, n9, n12, n17]
        exact keep.trans ((cKept r n13).trans (bKept r n26))
      · intro _
        exact ⟨by rw [row, pairValueRow, at23, cIndex], by rw [dst, pairOutputAddress, at21, at27]; rfl⟩
    · refine ⟨c, appendSteps (appendSteps storedKey room) value, ?_, live, rfl, rfl,
        fun r _ _ k _ h => (cKept r k).trans (bKept r h),
        (cKept 26#5 (by decide)).trans bPrev, fun h => (present h.2).elim⟩
      rw [if_neg (show ¬pairValuePresent s from fun h => present h.2)]
      exact cPC.trans (congrArg (base + ·) (if_pos (Nat.le_of_not_gt present)))
  · refine ⟨b, appendSteps storedKey room, ?_, live, rfl, rfl,
      fun r _ _ _ _ h => bKept r h, bPrev, fun h => (enough h.1).elim⟩
    simpa [pairValuePresent, enough, Nat.le_of_not_gt enough] using bPC

end Discv5.ENRDecode.ARM64
