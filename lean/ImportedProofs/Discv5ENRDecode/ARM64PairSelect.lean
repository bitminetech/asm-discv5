import ImportedProofs.Discv5ENRDecode.ARM64TableOrder

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def pairKeyAddress (s : State) : BitVec 64 :=
  s.readReg64 .x22 + s.mem.read64 (pairKeyRow s + 8)

def pairKeyWidth (s : State) : BitVec 64 := s.mem.read64 (pairKeyRow s + 16)

structure PairKeyAccess (s : State) : Prop where
  aligned : s.spAligned = true
  kind : s.mem.canRead (pairKeyRow s) 8 = true
  offset : s.mem.canRead (pairKeyRow s + 8) 8 = true
  width : s.mem.canRead (pairKeyRow s + 16) 8 = true
  previousWidth : s.readReg64 .x26 ≠ 0#64 → s.mem.canRead (s.sp + 96#64) 8 = true
  previousKey : s.mem.read64 (pairKeyRow s) = 1#64 → s.readReg64 .x26 ≠ 0#64 →
    ∀ i < (s.mem.read64 (s.sp + 96)).toNat, s.mem.canRead (s.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true
  currentKey : s.mem.read64 (pairKeyRow s) = 1#64 → s.readReg64 .x26 ≠ 0#64 →
    ∀ i < (pairKeyWidth s).toNat, s.mem.canRead (pairKeyAddress s + BitVec.ofNat 64 i) 1 = true

def pairKeyAccepted (s : State) : Prop :=
  s.mem.read64 (pairKeyRow s) = 1#64 ∧
    (s.readReg64 .x26 = 0#64 ∨ orderedFrom
      (readPayload s.mem (s.readReg64 .x26)) (readPayload s.mem (pairKeyAddress s))
      (s.mem.read64 (s.sp + 96)).toNat (pairKeyWidth s).toNat 0)

instance (s : State) : Decidable (pairKeyAccepted s) := by
  unfold pairKeyAccepted
  infer_instance

theorem selectOrderedPairKey {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x134) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (access : PairKeyAccess s) :
    ∃ t, Steps (program base target) s t ∧
      t.pc = (base + if pairKeyAccepted s then 0x198 else 0x494) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      (pairKeyAccepted s → t.readReg64 .x14 = pairKeyAddress s ∧ t.readReg64 .x15 = pairKeyWidth s) ∧
      (∀ r : BitVec 5, (r = 0#5 ∨ 19 ≤ r.toNat) → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let a := pairKeySelect base s
  have select := pairKeySelect_steps pc live loaded access.kind access.offset access.width
  have kept (r : BitVec 5) (ge : r = 0#5 ∨ 19 ≤ r.toNat) :
      a.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have n9 : r ≠ 9#5 := fun h => by simp [h] at ge
    have n12 : r ≠ 12#5 := fun h => by simp [h] at ge
    have n13 : r ≠ 13#5 := fun h => by simp [h] at ge
    have n14 : r ≠ 14#5 := fun h => by simp [h] at ge
    have n15 : r ≠ 15#5 := fun h => by simp [h] at ge
    by_cases kind : s.mem.read64 (pairKeyRow s) = 1#64 <;>
      simp [a, pairKeySelect, kind, State.setPC, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, n9, n12, n13, n14, n15]
  by_cases kind : s.mem.read64 (pairKeyRow s) = 1#64
  · have apc : a.pc = base + 0x154 := by simp [a, pairKeySelect, kind]
    have am : a.mem = s.mem := by simp only [a, pairKeySelect]; split <;> rfl
    have asp : a.sp = s.sp := by simp only [a, pairKeySelect]; split <;> rfl
    have alive : a.status = .Running := by simpa [a, pairKeySelect, kind] using live
    have aAddress : a.readReg64 .x14 = pairKeyAddress s := by
      simp (config := {decide := true}) [a, pairKeySelect, pairKeyAddress, kind, Reg.x14, Reg.x15]
    have aWidth : a.readReg64 .x15 = pairKeyWidth s := by
      simp [a, pairKeySelect, pairKeyWidth, kind, Reg.x15]
    have aPrev : a.readReg64 .x26 = s.readReg64 .x26 := kept 26#5 (Or.inr (by decide))
    let b := pairOrderEntry base a
    have start : Steps (program base target) a b := by
      apply pairOrderEntry_steps (base := base) (target := target) (s := a) apc alive (am.symm ▸ loaded)
      · simpa only [State.spAligned, asp] using access.aligned
      · intro nonzero
        rw [am, asp]
        exact access.previousWidth (aPrev ▸ nonzero)
    have keptB (r : BitVec 5) (n9 : r ≠ 9#5) (n16 : r ≠ 16#5) :
        b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
      simp only [b, pairOrderEntry]
      split
      · rfl
      · simp [State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n9, n16]
    have bAddress : b.readReg64 .x14 = pairKeyAddress s :=
      (keptB 14#5 (by decide) (by decide)).trans aAddress
    have bWidth : b.readReg64 .x15 = pairKeyWidth s :=
      (keptB 15#5 (by decide) (by decide)).trans aWidth
    have bPrev : b.readReg64 .x26 = s.readReg64 .x26 :=
      (keptB 26#5 (by decide) (by decide)).trans aPrev
    have bMem : b.mem = s.mem := by
      by_cases zero : a.readReg64 .x26 = 0#64 <;> simpa [b, pairOrderEntry, zero] using am
    have bSP : b.sp = s.sp := by
      by_cases zero : a.readReg64 .x26 = 0#64 <;> simpa [b, pairOrderEntry, zero] using asp
    have bLive : b.status = .Running := by
      by_cases zero : a.readReg64 .x26 = 0#64 <;> simpa [b, pairOrderEntry, zero] using alive
    have stable (r : BitVec 5) (ge : r = 0#5 ∨ 19 ≤ r.toNat) : b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have n9 : r ≠ 9#5 := fun h => by simp [h] at ge
      have n16 : r ≠ 16#5 := fun h => by simp [h] at ge
      exact (keptB r n9 n16).trans (kept r ge)
    by_cases zero : s.readReg64 .x26 = 0#64
    · refine ⟨b, appendSteps select start, ?_, bLive, bSP, bMem, fun _ => ⟨bAddress, bWidth⟩, stable⟩
      simp [b, pairOrderEntry, aPrev, zero, pairKeyAccepted, kind]
    · have bpc : b.pc = base + 0x160 := by simp [b, pairOrderEntry, aPrev, zero]
      have b16 : b.readReg64 .x16 = s.mem.read64 (s.sp + 96) := by
        simp (config := {decide := true}) [b, pairOrderEntry, aPrev, zero, Reg.x16, Reg.x9, am, asp]
      have b9 : b.readReg64 .x9 = 0#64 := by
        simp [b, pairOrderEntry, aPrev, zero, Reg.x9]
      have prevReads : ∀ i < (b.readReg64 .x16).toNat,
          b.mem.canRead (b.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true := by
        rw [bMem, bPrev, b16]
        exact access.previousKey kind zero
      have nextReads : ∀ i < (b.readReg64 .x15).toNat,
          b.mem.canRead (b.readReg64 .x14 + BitVec.ofNat 64 i) 1 = true := by
        rw [bMem, bAddress, bWidth]
        exact access.currentKey kind zero
      obtain ⟨t, cmp, tm, ts, tl, tk, tpc⟩ :=
        pairOrderLoop b bpc bLive (bMem.symm ▸ loaded) prevReads nextReads
      refine ⟨t, appendSteps (appendSteps select start) cmp, ?_, tl, ts.trans bSP, tm.trans bMem,
        fun _ => ⟨(tk 14#5 (by decide) (by decide) (by decide) (by decide)).trans bAddress,
          (tk 15#5 (by decide) (by decide) (by decide) (by decide)).trans bWidth⟩, ?_⟩
      · simpa only [bMem, bPrev, bAddress, b16, bWidth, b9, BitVec.toNat_zero,
          pairKeyAccepted, kind, true_and, zero, false_or] using tpc
      · intro r ge
        have n9 : r ≠ 9#5 := fun h => by simp [h] at ge
        have n10 : r ≠ 10#5 := fun h => by simp [h] at ge
        have n11 : r ≠ 11#5 := fun h => by simp [h] at ge
        have n16 : r ≠ 16#5 := fun h => by simp [h] at ge
        exact (tk r n9 n10 n11 n16).trans (stable r ge)
  · refine ⟨a, select, ?_, ?_, ?_, ?_, ?_, kept⟩
    · simp [a, pairKeySelect, kind, pairKeyAccepted]
    · simpa [a, pairKeySelect, kind] using live
    · simp only [a, pairKeySelect]
      split <;> rfl
    · simp only [a, pairKeySelect]
      split <;> rfl
    · intro accepted
      exact (kind accepted.1).elim

theorem pairKeyAccepted_iff {s : State} (prev next : ByteArray)
    (prevWidth : (s.mem.read64 (s.sp + 96)).toNat = prev.data.toList.length)
    (nextWidth : (pairKeyWidth s).toNat = next.data.toList.length)
    (prevBytes : ∀ i, (hi : i < prev.data.toList.length) →
      readPayload s.mem (s.readReg64 .x26) i = prev.data.toList[i].toBitVec)
    (nextBytes : ∀ i, (hi : i < next.data.toList.length) →
      readPayload s.mem (pairKeyAddress s) i = next.data.toList[i].toBitVec) :
    pairKeyAccepted s ↔ s.mem.read64 (pairKeyRow s) = 1#64 ∧
      (s.readReg64 .x26 = 0#64 ∨ EthLib.Networking.Enr.keyLt prev next) := by
  unfold pairKeyAccepted
  rw [prevWidth, nextWidth, orderedFrom_drop prev.data.toList next.data.toList _ _ 0 (by omega) prevBytes nextBytes]
  simp [EthLib.Networking.Enr.keyLt]

end Discv5.ENRDecode.ARM64
