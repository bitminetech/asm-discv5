import ImportedProofs.Discv5ENRDecode.ARM64PairOrder
import EthLib.Networking.Enr.Record

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem orderedFrom_drop (prev next : List UInt8) (a b : Nat → BitVec 8) (cursor : Nat)
    (fits : cursor ≤ prev.length)
    (bytesA : ∀ i, (hi : i < prev.length) → a i = prev[i].toBitVec)
    (bytesB : ∀ i, (hi : i < next.length) → b i = next[i].toBitVec) :
    orderedFrom a b prev.length next.length cursor = decide (prev.drop cursor < next.drop cursor) := by
  rw [orderedFrom]
  by_cases inA : cursor < prev.length
  · rw [if_pos inA]
    by_cases inB : cursor < next.length
    · rw [if_pos inB]
      have splitA : prev.drop cursor = prev[cursor] :: prev.drop (cursor + 1) :=
        List.drop_eq_getElem_cons inA
      have splitB : next.drop cursor = next[cursor] :: next.drop (cursor + 1) :=
        List.drop_eq_getElem_cons inB
      rw [splitA, splitB]
      by_cases same : a cursor = b cursor
      · rw [if_pos same, orderedFrom_drop prev next a b (cursor + 1) (by omega) bytesA bytesB]
        have eq : prev[cursor] = next[cursor] := UInt8.toBitVec_inj.mp ((bytesA cursor inA).symm.trans
          (same.trans (bytesB cursor inB)))
        apply Bool.eq_iff_iff.mpr
        have no : ¬next[cursor] < next[cursor] := by
          change ¬next[cursor].toNat < next[cursor].toNat
          omega
        simp only [decide_eq_true_eq, List.cons_lt_cons_iff, eq, no, true_and, false_or]
      · rw [if_neg same]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.cons_lt_cons_iff]
        have neq : prev[cursor] ≠ next[cursor] := fun h => same
          ((bytesA cursor inA).trans ((congrArg UInt8.toBitVec h).trans (bytesB cursor inB).symm))
        rw [bytesA cursor inA, bytesB cursor inB]
        simp only [neq, false_and, or_false]
        rfl
    · rw [if_neg inB, List.drop_eq_getElem_cons inA, List.drop_eq_nil_of_le (Nat.le_of_not_gt inB)]
      simp
  · have same : cursor = prev.length := by omega
    rw [if_neg inA, List.drop_eq_nil_of_le (Nat.le_of_not_gt inA)]
    by_cases inB : cursor < next.length
    · have splitB : next.drop cursor = next[cursor] :: next.drop (cursor + 1) :=
        List.drop_eq_getElem_cons inB
      have shorter : prev.length < next.length := same ▸ inB
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, splitB, List.nil_lt_cons, shorter]
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt inB)]
      have noShorter : ¬prev.length < next.length := by omega
      simp [noShorter]
termination_by prev.length - cursor

/-- Connect the retired byte comparison loop directly to EthLib's strict
key order. The key-byte facts are the projections of the checked RLP rows. -/
theorem pairOrderEthLib {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (prev next : ByteArray)
    (pc : s.pc = base + 0x160) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (first : s.readReg64 .x9 = 0)
    (sizePrev : (s.readReg64 .x16).toNat = prev.data.toList.length)
    (sizeNext : (s.readReg64 .x15).toNat = next.data.toList.length)
    (keyPrev : ∀ i, (hi : i < prev.data.toList.length) →
      readPayload s.mem (s.readReg64 .x26) i = prev.data.toList[i].toBitVec)
    (keyNext : ∀ i, (hi : i < next.data.toList.length) →
      readPayload s.mem (s.readReg64 .x14) i = next.data.toList[i].toBitVec)
    (readPrev : ∀ i < (s.readReg64 .x16).toNat,
      s.mem.canRead (s.readReg64 .x26 + BitVec.ofNat 64 i) 1 = true)
    (readNext : ∀ i < (s.readReg64 .x15).toNat,
      s.mem.canRead (s.readReg64 .x14 + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 16#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if EthLib.Networking.Enr.keyLt prev next then 0x198 else 0x494) := by
  obtain ⟨t, path, tm, ts, tl, tr, endPC⟩ := pairOrderLoop s pc live loaded readPrev readNext
  refine ⟨t, path, tm, ts, tl, tr, ?_⟩
  have order := orderedFrom_drop prev.data.toList next.data.toList
    (readPayload s.mem (s.readReg64 .x26)) (readPayload s.mem (s.readReg64 .x14)) 0
    (Nat.zero_le _) keyPrev keyNext
  rw [first, sizePrev, sizeNext] at endPC
  change t.pc = base + (if orderedFrom _ _ _ _ 0 then 0x198 else 0x494) at endPC
  rw [order] at endPC
  simpa [EthLib.Networking.Enr.keyLt] using endPC

end Discv5.ENRDecode.ARM64
