import Equal.Discv5MsgFinishRISCV64
import Proofs.Discv5RequestMessageRISCV64FinishBoundary
import Proofs.Discv5RequestMessageRISCV64Replay
import Proofs.Discv5RequestMessageRISCV64Return

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

theorem finish_checked {p : Placement} {initial s : Machine} {base : Address}
    (checked : Equal MsgFinish.RISCV64.requirements)
    (entry : Entry p initial base) (frame : Frame p initial s)
    (entered : MsgFinish.RISCV64.Entry p s (finishTarget base))
    (stackFits : MsgFinish.RISCV64.stack s = nested initial)
    (outFits : ∀ a, (MsgFinish.RISCV64.output s).Contains a → (output initial).Contains a) :
    ∃ t trace, MsgFinish.RISCV64.Completed (finishTarget base) s t trace ∧
      Frame p initial t ∧ trace.length ≤ 9200 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      t.regs.get? .PC = some (link s) ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t (MsgFinish.RISCV64.output s).size
        (MsgFinish.RISCV64.destination s) = MsgFinish.RISCV64.encoded p s ∧
      (∀ a, (stack initial).Contains a → t.mem.get? (p.physical a).toNat = s.mem.get? (p.physical a).toNat) := by
  obtain ⟨t, trace, call, count, _, _⟩ := checked.termination p s (finishTarget base) entered
  obtain ⟨returned, sp, saved, kept⟩ := checked.abi p s (finishTarget base) t trace entered call
  obtain ⟨_, metadata, outside⟩ := checked.memorySafety p s (finishTarget base) t trace entered call
  have execution := MsgFinish.RISCV64.execution_of_completed _root_.RISCV64.discv5_rlp_header.equal
    _root_.RISCV64.discv5_copy.equal entered call
  have tFrame : Frame p initial t := by
    refine ⟨⟨frame.stable.1.trans kept, frame.stable.2.trans metadata⟩, ?_, ?_,
      Discv5.RISCV64.RegistersPresent.trans frame.slots execution.frame.slots⟩
    · intro address unowned
      apply Eq.trans (outside address _) (frame.outside address unowned)
      rintro ⟨a, inside, eq⟩
      apply unowned
      rcases inside with stackByte | outputByte
      · exact ⟨a, ⟨nested initial, by simp [owned], stackFits ▸ stackByte⟩, eq⟩
      · exact ⟨a, ⟨output initial, by simp [owned], outFits a outputByte⟩, eq⟩
    · intro i fits available
      rw [saved i fits]
      exact frame.present i fits available
  have stackSeparate (a : Address) (inside : (stack initial).Contains a) :
      ¬MsgFinish.RISCV64.PhysicalOutputOrStack p s (p.physical a) := by
    rintro ⟨v, hit, same⟩
    have sep := (List.pairwise_cons.mp entry.ownedApart).1
    rcases hit with nest | out
    · have vIn : (nested initial).Contains v := stackFits ▸ nest
      have eq := entry.platform.ownedDistinct a v ⟨stack initial, by simp [owned], inside⟩
        ⟨nested initial, by simp [owned], vIn⟩ same
      exact sep (nested initial) (by simp) a inside (eq ▸ vIn)
    · have eq := entry.platform.ownedDistinct a v ⟨stack initial, by simp [owned], inside⟩
          ⟨output initial, by simp [owned], outFits v out⟩ same
      exact sep (output initial) (by simp) a inside (eq ▸ outFits v out)
  exact ⟨t, trace, call, tFrame, count, sp, returned, saved,
    checked.reference p s (finishTarget base) t trace entered call,
    fun a inside => outside _ (stackSeparate a inside)⟩

end Discv5.RequestMessage.RISCV64
