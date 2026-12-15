import Proofs.Discv5ShellReceiveMacOSArm64SingleWait

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

theorem SavedFrame.trans {s u t : State} (left : SavedFrame s u)
    (right : SavedFrame u t) : SavedFrame s t := by
  refine ⟨right.1.trans left.1, ?_⟩
  intro n hn
  have eq := right.2 n hn
  rw [left.1] at eq
  exact eq.trans (left.2 n hn)

theorem scale_spills {s t : State} {params : ClockInputs}
    (stack : t.sp = s.sp) (memory : t.mem = scaleMemory s params) : SavedFrame s t := by
  refine ⟨stack,?_⟩
  intro n within
  apply same_word
  intro i fit
  have small : n+i < 64 := by omega
  rw [memory,BitVec.add_assoc,← BitVec.ofNat_add]
  change ((s.mem.write32 (s.sp + 216) params.numerator).write32
    (s.sp + 216 + 4) params.denominator).cells _ = _
  rw [BitVec.add_assoc]
  refine (word_outside _ _ (stack_separation s.sp (off := 220) small (by decide) (by decide))).trans ?_
  exact word_outside _ _ (stack_separation s.sp (off := 216) small (by decide) (by decide))

theorem scale_poll_space {base stop : Address} {s t : State} {exports : String → Address}
    {process : ProcessView} {params : ClockInputs}
    (h : PollSpace base stop exports s process) (stack : t.sp = s.sp)
    (kept : Kept s t) (stores : t.mem = scaleMemory s params)
    (loans : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) t.mem) :
    PollSpace base stop exports t process := by
  have ctx : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := kept.socket
  have event : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := kept.event
  refine ⟨?_,⟨?_,?_,?_,?_⟩,h.err,?_,?_,h.slide⟩
  · rw [stack,event]; exact loans
  · rw [ctx,stores]
    exact readable_word (readable_word h.record.read _ _) _ _
  · rw [stores,stack]
    unfold scaleMemory timebaseReturn Memory.write32 Memory.canWrite
    dsimp only
    simp only [patch_allPerm]
    exact h.record.write
  · rw [stack]; exact h.record.space
  · unfold State.spAligned; rw [stack]; exact h.record.aligned
  · rw [stack]; exact h.errSaved
  · unfold EventApart; rw [stack,event]; exact h.event

end Discv5.ShellReceive.MacOS.ARM64
