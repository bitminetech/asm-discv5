import Proofs.Discv5ShellReceiveRISCV64LinuxFirst
import Requirements.Discv5ShellReceiveRISCV64LinuxNative

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

theorem deadlineLoadGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial) :
    LoadGranted initial (some (deadlineWord initial).base) := by
  have loan := readWordGrant entry (region := deadlineWord initial) (by simp [readableRegions])
    (entry.loanAlignment _ (by simp)) (offset := 0) (by decide) (by change 8 ≤ 8; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loan

theorem socketLoadGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial) :
    LoadGranted initial (some (context initial).base) := by
  have loan := readWordGrant entry (region := context initial) (by simp [readableRegions])
    (entry.loanAlignment _ (by simp)) (offset := 0) (by decide) (by change 8 ≤ 64; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loan

theorem deadlineWordStable {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s : Machine} (entry : Entry place table socket deadline initial)
    (frame : Kept place initial initial s) :
    WordAt place s (deadlineWord initial).base deadline.toBitVec := by
  have valid := entry.valid (deadlineWord initial) (by simp [stableRegions])
  have span := region_span valid (offset := 0) (width := 8) (show 0 + 8 ≤ (deadlineWord initial).size from by change 8 ≤ 8; decide)
  have granted : Span (deadlineWord initial) (deadlineWord initial).base 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  exact WordAt.immutable entry (by simp [stableRegions]) frame granted entry.storedDeadline

theorem socketWordStable {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial s : Machine} (entry : Entry place table socket deadline initial)
    (frame : Kept place initial initial s) :
    WordAt place s (context initial).base socket.descriptor.toBitVec := by
  have valid := entry.valid (context initial) (by simp [stableRegions])
  have span := region_span valid (offset := 0) (width := 8) (show 0 + 8 ≤ (context initial).size from by change 8 ≤ 64; decide)
  have granted : Span (context initial) (context initial).base 8 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  exact WordAt.immutable entry (by simp [stableRegions]) frame granted entry.storedSocket

theorem nonnegativeDelay (deadline : UInt64) (first : ClockCompletion) :
    BitVec.ofNat 64 (requestedMillis deadline first) =
      if deadline.toNat ≤ (observedClock first.reply).encoded.toNat then 0#64
      else deadline.toBitVec - Discv5.ShellNow.reference first.reply := by
  have d : deadline.toBitVec.toNat = deadline.toNat := rfl
  have n : (Discv5.ShellNow.reference first.reply).toNat = (observedClock first.reply).encoded.toNat := by
    rw [← observed_clock_word]
    rfl
  unfold requestedMillis remaining
  split
  next expired =>
    rw [Nat.sub_eq_zero_of_le expired]
  next waiting =>
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (show Discv5.ShellNow.reference first.reply ≤ deadline.toBitVec by
      change (Discv5.ShellNow.reference first.reply).toNat ≤ deadline.toBitVec.toNat
      rw [n, d]
      omega), d, n, BitVec.toNat_ofNat]
    have bound := deadline.toBitVec.isLt
    rw [d] at bound
    exact Nat.mod_eq_of_lt (by omega)

theorem waitSeconds (ms : Nat) (bound : ms < 2^64) :
    ((BitVec.ofNat 64 ms).toNat / 1000) = ms / 1000 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem waitNanos (ms : Nat) (bound : ms < 2^64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 ms).toNat % 1000) * 1000000#64 =
      BitVec.ofNat 64 (ms % 1000 * 1000000) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.ofNat_mul]

theorem waitFits (deadline : UInt64) (first : ClockCompletion) :
    requestedMillis deadline first < 2^64 := by
  have bound := deadline.toBitVec.isLt
  change deadline.toNat < 2^64 at bound
  unfold requestedMillis remaining
  omega

end Discv5.ShellReceive.RISCV64.Linux
