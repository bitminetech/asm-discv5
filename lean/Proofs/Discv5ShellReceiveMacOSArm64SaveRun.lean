import Proofs.Discv5ShellReceiveMacOSArm64ABI
import Proofs.Discv5ShellReceiveMacOSArm64BlockRun
import Proofs.Discv5ShellReceiveMacOSArm64ImageFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.Bucket.ARM64 (savePair)

/-- Separation for the eight words of the caller's preserved register bank. -/
def SaveSpace (base : Address) (s : State) : Prop :=
  ∀ n : Fin 8, ∀ a, Within base (4 * Linked.words.length) a →
    ¬ Within (s.sp - 272 + BitVec.ofNat 64 (8 * n.val)) 8 a

theorem save_images {base : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (space : SaveSpace base s) :
    ∀ i : Fin 9, Loaded Linked.words base (saveState s i.val).mem := by
  have first : Loaded Linked.words base (enterStack s).mem := by
    apply loaded_write_word
    · apply loaded_write_word image
      have zero := space ⟨0, by decide⟩
      change ∀ a, _ → ¬ Within (s.sp - 272#64 + 0#64) 8 a at zero
      rwa [BitVec.add_zero] at zero
    · exact space ⟨1, by decide⟩
  have pair19 : Loaded Linked.words base (save19 s).mem := by
    apply loaded_write_word
    · apply loaded_write_word first
      exact space ⟨2, by decide⟩
    · change ∀ a, _ → ¬ Within (s.sp - 272 + 16 + 8) 8 a
      rw [BitVec.add_assoc]
      exact space ⟨3, by decide⟩
  have pair21 : Loaded Linked.words base (save21 s).mem := by
    apply loaded_write_word
    · apply loaded_write_word pair19
      exact space ⟨4, by decide⟩
    · change ∀ a, _ → ¬ Within (s.sp - 272 + 32 + 8) 8 a
      rw [BitVec.add_assoc]
      exact space ⟨5, by decide⟩
  have pair23 : Loaded Linked.words base (save23 s).mem := by
    apply loaded_write_word
    · apply loaded_write_word pair21
      exact space ⟨6, by decide⟩
    · change ∀ a, _ → ¬ Within (s.sp - 272 + 48 + 8) 8 a
      rw [BitVec.add_assoc]
      exact space ⟨7, by decide⟩
  rintro ⟨n,h⟩
  have split : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact image
  · exact first
  · exact first
  · exact pair19
  · exact pair21
  all_goals exact pair23

theorem save_segment {s : State} {stop : Address}
    (image : Loaded Linked.words s.pc s.mem) (space : SaveSpace s.pc s)
    (aligned : s.spAligned = true) (frame : s.mem.canWrite (s.sp - 272) 272 = true)
    (live : s.status = .Running) (outside : ∀ i : Slot, sitePC s.pc i.val ≠ stop) :
    ∃ trace, trace.length = 8 ∧ Segment s.pc stop s trace (entryState s) ∧
      (entryState s).pc = sitePC s.pc 8 ∧ (entryState s).status = .Running ∧
      Loaded Linked.words s.pc (entryState s).mem := by
  have images := save_images image space
  have block : Block s.pc 0 8 (saveState s) saveInstruction := by
    refine ⟨by rw [Linked.length]; decide, ?_, live, ?_, ?_,
      entry_execution_from_grant s.pc s aligned frame, ?_⟩
    · simp [sitePC, saveState]
    · exact fun i => images ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    · decide +kernel
    · rintro ⟨n,h⟩
      change (saveState s (n+1)).pc = (saveState s n).pc + 4 ∧
        (saveState s (n+1)).status = (saveState s n).status
      rcases saveCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [saveState, entryState, enterStack, enterFrame, save19, save21, save23,
          State.advancePC, State.writeReg64, State.setMem, savePair] <;> constructor <;> first | rfl | trivial
  obtain ⟨tr, len, run, next, ok⟩ := block.run outside 8 (by decide)
  exact ⟨tr, len, run, next, ok, images ⟨8, by decide⟩⟩

end Discv5.ShellReceive.MacOS.ARM64
