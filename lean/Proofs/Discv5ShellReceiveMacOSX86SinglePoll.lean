import Proofs.Discv5ShellReceiveMacOSX86ServiceRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def pollImport : Image UInt8 := intelImages[15]

theorem poll_member : pollImport ∈ intelImages :=
  List.getElem_mem (by decide : 15 < intelImages.length)

theorem poll_location : pollImport.callOffset = 719 ∧ pollImport.symbol = "_poll" := by decide +kernel

theorem record_after_call {s : Cpu} {p : Val} {m : Mem} (h : SingleRecord s p m) (link : Val) :
    SingleRecord s p (m.writeSize .q (p - 8) link) := by
  have word (k : Nat) (hk : k ≤ 156) :
      (m.writeSize .q (p - 8) link).readSize .d (p + BitVec.ofNat 64 k) =
        m.readSize .d (p + BitVec.ofNat 64 k) := by
    apply read_dword_same
    intro i hi
    apply Discv5.Bucket.X86_64.writeN_outside m _ _ link 8
    intro j hj eq
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_inj] at eq
    have same := congrArg BitVec.toNat eq
    simp [BitVec.toNat_add] at same
    omega
  exact ⟨(word 152 (by decide)).trans h.1, (word 156 (by decide)).trans h.2⟩

structure PollLoans (s : Cpu) : Prop where
  outside : ReturnOutside s
  landing : canonical (s.rip + 686) = true
  record : Excludes s (PollApart (s.regs.rsp - 264))
  target : canonical (rebaseAddress s.rip pollImport.trampoline) = true
  separate : ImportDisjoint s.rip (s.regs.rsp - 264 - 8)
  stack : Excludes s (WordApart (s.regs.rsp - 264 - 8))

def pollAt (exports : String → Val) (u : Cpu) := serviceState pollImport exports (singlePollCall u)

theorem poll_invocation {s u : Cpu} {exports : String → Val} {c : ClockReply}
    (entry : Decision s exports c u) (loans : PollLoans s)
    (select : NoTimer (waitPlan s c)) :
    ∃ trace v, Segment s.rip (continuation s) u trace (singlePollCall v) ∧ trace.length ≤ 7 ∧
      Context s exports v ∧
      ServiceLoans s (singlePollCall v) exports pollImport ∧
      ServiceRun s (singlePollCall v) exports pollImport (pollAt exports v) ∧
      (pollAt exports v).rip = exports "_poll" ∧
      request .poll (pollAt exports v) = .poll (v.regs.rsp + 152) 1
        (UInt32.ofBitVec ((pollTimeout (waitPlan s c)).truncate 32)) ∧
      SingleRecord s v.regs.rsp (pollAt exports v).mem ∧ Stable s exports (pollAt exports v).mem := by
  obtain ⟨front, v, n, choice, start, pc, timeout⟩ := clock_to_poll entry loans.outside select loans.landing
  obtain ⟨tail, m, args, saved, next, live, stack, _, fds, count, wait⟩ :=
    poll_setup_segment start loans.outside pc (by rw [start.stack]; exact loans.record)
  have h : ServiceLoans s (singlePollCall v) exports pollImport :=
    ⟨saved, live, next, by rw [next]; exact loans.outside 141, loans.target,
      by rw [stack, start.stack]; exact loans.separate, by rw [stack, start.stack]; exact loans.stack⟩
  obtain ⟨called, stable, mem, regs, _⟩ := service_call poll_member (by decide +kernel) h
  refine ⟨_, v, choice.append args, ?_, start, h, called, called.2.2, ?_, ?_, stable⟩
  · rw [List.length_append, m]; omega
  · simp only [request, pollAt, regs, fds, count, wait, timeout]
    rfl
  · rw [pollAt, mem, stack]; exact record_after_call (poll_record start) _

end Discv5.ShellReceive.MacOS.X86_64
