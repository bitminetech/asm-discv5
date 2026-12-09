import Proofs.Discv5WakeupRISCV64Payload

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def restoreTrace (base : Address) (initial : Machine) :=
  [event base 36 (Saved.link.address initial), event base 37 (Saved.minimum.address initial),
   event base 38 (Saved.state.address initial), event base 39 (Saved.scratch.address initial), event base 40, event base 41]

theorem finish {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (values : SavedValues initial) (cursor : Cursor p initial base 34 s)
    (result deadline : Address) (haveResult : Gpr.read s .a0 = some result)
    (haveDeadline : Gpr.read s .s0 = some deadline) (sp : Gpr.read s .sp = some (stack initial).base)
    (saved : ∀ save : Saved, readWord p s (save.address initial) = save.value values)
    (owned : result ≠ 0#64 → ∀ i < 8, CanWrite p initial (result + 16#64 + BitVec.ofNat 64 i))
    (aligned : result ≠ 0#64 → (result + 16#64).toNat % 8 = 0)
    (apart : result ≠ 0#64 → ∀ save : Saved, ∀ i < 8, ∀ j < 8,
      p.physical (save.address initial + BitVec.ofNat 64 i) ≠ p.physical (result + 16#64 + BitVec.ofNat 64 j)) :
    ∃ t, Replay base (link initial) s (payloadTrace base result ++ restoreTrace base initial) t ∧
      Frame p initial t ∧ t.regs.get? .PC = some (link initial) ∧ Gpr.read t .ra = some (link initial) ∧
      Gpr.read t .s0 = some values.minimum ∧ Gpr.read t .s1 = some values.state ∧
      Gpr.read t .s10 = some values.scratch ∧ Gpr.read t .sp = some (stackPointer initial) ∧
      Gpr.read t .a0 = some result ∧
      (result = 0#64 → t.mem = s.mem) ∧
      (result ≠ 0#64 → t.mem = (Discv5.Bucket.RISCV64.patchWord s (p.physical (result + 16#64)) deadline).mem) := by
  obtain ⟨a, payload, at36, regs, zeroMem, patchMem⟩ := publish_payload entry cursor result deadline haveResult haveDeadline owned aligned
  have words (save : Saved) : readWord p a (save.address initial) = save.value values := by
    by_cases zero : result = 0#64
    · have mem := zeroMem zero
      rw [show readWord p a (save.address initial) = readWord p s (save.address initial) by
        simp [readWord, Discv5.Action.RISCV64.readWord, same_view mem]]
      exact saved save
    · exact (payload_preserves_word entry (owned zero) (aligned zero) (apart zero save) (patchMem zero)).trans (saved save)
  have aSP : Gpr.read a .sp = some (stack initial).base := (regs .sp).trans sp
  obtain ⟨b, restore, at41, ra, minimum, state, scratchReg, stackReg, memory, kept⟩ := restore_frame entry at36 aSP
  have ra' : b.regs.get? .x1 = some (link initial) := by simpa [Gpr.read, Saved.value] using ra.trans (congrArg some (words .link))
  obtain ⟨ret, frame⟩ := return_path entry at41 ra'
  let t := jumpTo b (link initial)
  refine ⟨t, ?_, frame, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [restoreTrace, List.append_assoc] using payload.append (restore.append ret)
  · change Gpr.read (jumpTo b (link initial)) .ra = _
    rw [Gpr.read_jump]
    exact ra'
  · rw [Gpr.read_jump, minimum, words .minimum]
    rfl
  · rw [Gpr.read_jump, state, words .state]
    rfl
  · rw [Gpr.read_jump, scratchReg, words .scratch]
    rfl
  · change Gpr.read (jumpTo b (link initial)) .sp = _
    rw [Gpr.read_jump]
    exact stackReg
  · rw [Gpr.read_jump, kept .a0 (by decide) (by decide) (by decide) (by decide) (by decide), regs .a0]
    exact haveResult
  · intro zero
    exact (jump_mem _ _).trans (memory.trans (zeroMem zero))
  · intro nonzero
    exact (jump_mem _ _).trans (memory.trans (patchMem nonzero))

end Discv5.Wakeup.RISCV64
