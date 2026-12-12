import Reference.Discv5ShellReceiveWindowsWait

namespace Discv5.ShellReceive.WindowsWait

/-- The unsigned subtract used by both wrappers. In the underflow case
the wrapper clears the word before applying the Winsock cap. -/
def nonnegativeDelta (deadline now : BitVec 64) : BitVec 64 :=
  if deadline.toNat < now.toNat then 0 else deadline - now

def pollIntervalWord (deadline now : BitVec 64) : BitVec 64 :=
  let delta := nonnegativeDelta deadline now
  if maxPollInterval < delta.toNat then BitVec.ofNat 64 maxPollInterval else delta

theorem delta_toNat (deadline now : BitVec 64) :
    (nonnegativeDelta deadline now).toNat = deadline.toNat - now.toNat := by
  unfold nonnegativeDelta
  split
  · simp
    omega
  · rw [BitVec.toNat_sub_of_le]
    exact (BitVec.le_def).2 (Nat.le_of_not_gt (by assumption))

theorem pollIntervalWord_toNat (deadline now : UInt64) :
    (pollIntervalWord deadline.toBitVec now.toBitVec).toNat = interval deadline now := by
  unfold pollIntervalWord interval remaining
  dsimp only
  split
  · rename_i fits
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : maxPollInterval < 2 ^ 64), Nat.min_eq_left]
    simpa only [delta_toNat, UInt64.toNat_toBitVec] using (Nat.le_of_lt fits)
  · rename_i fits
    have small := Nat.le_of_not_gt fits
    simp only [delta_toNat, UInt64.toNat_toBitVec] at small ⊢
    exact (Nat.min_eq_right small).symm

theorem pollArgument (deadline now : UInt64) :
    ((pollIntervalWord deadline.toBitVec now.toBitVec).truncate 32).toNat = interval deadline now := by
  change (pollIntervalWord deadline.toBitVec now.toBitVec).toNat % 2 ^ 32 = _
  rw [pollIntervalWord_toNat]
  have cap := interval_fits deadline now
  exact Nat.mod_eq_of_lt (by omega)

theorem pollArgument_zero {deadline now : UInt64} :
    (pollIntervalWord deadline.toBitVec now.toBitVec).truncate 32 = 0 ↔
      deadline.toNat ≤ now.toNat := by
  rw [← interval_zero (deadline := deadline) (sample := now), ← pollArgument deadline now]
  change _ = 0#32 ↔ _ = (0#32).toNat
  exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

/-- Different words in the public event header have no aliased bytes,
including under machine-address addition. -/
theorem headerWordsApart (pointer : BitVec 64) (reader writer i j : Nat)
    (readFits : reader + 8 ≤ 24) (writeFits : writer + 8 ≤ 24)
    (apart : reader + 8 ≤ writer ∨ writer + 8 ≤ reader)
    (readByte : i < 8) (writeByte : j < 8) :
    pointer + BitVec.ofNat 64 reader + BitVec.ofNat 64 i ≠
      pointer + BitVec.ofNat 64 writer + BitVec.ofNat 64 j := by
  intro same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.add_right_inj] at same
  have equal := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat] at equal
  rw [Nat.mod_eq_of_lt (by omega : reader + i < 2^64),
    Nat.mod_eq_of_lt (by omega : writer + j < 2^64)] at equal
  omega

end Discv5.ShellReceive.WindowsWait
