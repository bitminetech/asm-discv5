import Proofs.Discv5ShellReceiveARM64LinuxEndpointFrame

namespace Discv5.ShellReceive.ARM64.Linux
open Arm64 Discv5.Baseline

set_option maxHeartbeats 1600000
theorem saved_putEvent {table socket deadline s t}
    (e : Entry table socket deadline s) (saved : Saved s t)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base) (off : Nat)
    (fits : off + 8 ≤ eventCapacity) (src : BitVec 5) :
    Saved s (putEvent t (BitVec.ofNat 64 off) src) := by
  apply saved_event e saved
  intro a outside
  change (t.mem.write64 (t.readReg64 (.gpr 21) + BitVec.ofNat 64 off) _).cells a = _
  rw [eventAddr]
  apply Discv5.Bucket.ARM64.write64_outside
  rintro ⟨i, fit, loc⟩
  apply outside
  rw [loc]
  exact offset_span (e.regions (eventStorage s) (by simp [writableRegions]))
    (off := off) (width := 8) fits i fit

private theorem saved_datagram_header {table socket deadline s t}
    (e : Entry table socket deadline s) (saved : Saved s t)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base) :
    Saved s (datagramHeader t) := by
  have length : Saved s (datagramLen t) := saved_putEvent e saved eventAddr 48 (by decide) 22
  have mid : Saved s (datagramRound t) := saved_same_memory rfl length
  have size : Saved s (datagramSize t) := saved_putEvent e mid eventAddr 0 (by decide) 9
  have kind : Saved s (datagramKind t) := saved_same_memory rfl size
  exact saved_putEvent e kind eventAddr 8 (by decide) 10

theorem pad_datagram {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (saved : Saved s t) (running : t.status = .Running)
    (stack : t.sp = localBase s) (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (position : t.pc = pcAt s.pc 62) (size : (t.readReg64 (.gpr 22)).toNat ≤ 1280) :
    ∃ trace u, Replay s t trace [] u ∧
      trace.length ≤ 39 ∧ Frame s u ∧ Saved s u ∧ u.sp = localBase s ∧
      u.status = .Running ∧ u.pc = pcAt s.pc 81 ∧
      u.mem = padMemory s (datagramHeader t).mem
        (56 + (t.readReg64 (.gpr 22)).toNat) (tailPadding (t.readReg64 (.gpr 22)).toNat) := by
  let length := (t.readReg64 (.gpr 22)).toNat
  have room : 56 + length + tailPadding length ≤ eventCapacity := by
    have all : ∀ n : Fin 1281, 56 + n.val + tailPadding n.val ≤ eventCapacity := by decide +kernel
    exact all ⟨length, Nat.lt_succ_of_le size⟩
  obtain ⟨header, write, headerLen, headerSafe, at68⟩ := datagram_header e stable running eventAddr position
  obtain ⟨prep, prepSteps, prepLen, at71⟩ := pad_setup e headerSafe running at68
  let start := padEntry (datagramHeader t)
  have first : start.readReg64 (.gpr 10) = padAddress s (56 + length) := by
    change t.readReg64 (.gpr 21) + 56#64 + t.readReg64 (.gpr 22) = _
    rw [eventAddr, padAddress, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  have last : start.readReg64 (.gpr 11) = padAddress s (56 + length + tailPadding length) := by
    change t.readReg64 (.gpr 21) + rounded (t.readReg64 (.gpr 22)) = _
    rw [eventAddr, padAddress, ← rounded_value _ size, BitVec.ofNat_toNat]
    rfl
  obtain ⟨rest, u, tail, tailLen, finalFrame, finalRunning, finalPC, finalSP, finalMem⟩ :=
    pad_run e (tailPadding length) start (56 + length) room headerSafe running at71 first last
  refine ⟨_, u, (write.append prepSteps).append tail, ?_, finalFrame, ?_, finalSP.trans stack,
    finalRunning, finalPC, finalMem⟩
  · simp only [List.length_append, headerLen, prepLen, tailLen]
    have bound := tailPadding_lt length
    omega
  · exact pad_memory_saved e (saved_datagram_header e saved eventAddr) _ _ room finalMem

end Discv5.ShellReceive.ARM64.Linux
