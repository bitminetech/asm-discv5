import Proofs.Discv5ShellReceiveARM64LinuxStatus

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem write16_bytes (m : Memory) (addr : Address) (value : BitVec 16) :
    m.write16 addr value = m.writeBytes addr [value.extractLsb' 0 8, value.extractLsb' 8 8] := by
  unfold Memory.write16 Memory.writeBytes
  rw [BitVec.add_zero]
  rfl

theorem poll_return_frame {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (record : t.readReg64 .x0 = localBase s + (200 : Address))
    (interval : t.readReg64 .x2 = 0 ∨ t.readReg64 .x2 = localBase s + (208 : Address))
    (completion : PollCompletion) :
    Frame s (returnFromTrap t completion.result (completion.memory t)) := by
  let addr := localBase s + (200 : Address) + 6
  let updated := completion.revents.elim t.mem fun bits => t.mem.write16 addr bits
  have revents : Frame s (t.setMem updated) := by
    cases info : completion.revents with
    | none =>
      unfold updated
      rw [info]
      dsimp only [Option.elim]
      exact stable
    | some bits =>
      unfold updated
      rw [info]
      dsimp only [Option.elim]
      rw [write16_bytes]
      apply frame_bytes stable
      intro j within
      refine ⟨frame s, by simp [writableRegions], ?_⟩
      unfold addr
      rw [BitVec.add_assoc (localBase s)]
      exact local_span e (off := 206) (width := 2) (by decide) j within
  have memory := show completion.memory t =
      (if t.readReg64 .x2 = 0 then updated else
        completion.residual.elim updated fun (seconds, nanos) =>
          (updated.write64 (t.readReg64 .x2) seconds).write64 (t.readReg64 .x2 + 8) nanos) from by
    unfold PollCompletion.memory updated addr
    rw [record]
  rcases interval with noWait | bounded
  · have same : completion.memory t = updated := by rw [memory, noWait, if_pos rfl]
    exact frame_same_memory (t := t.setMem updated)
      (u := returnFromTrap t completion.result (completion.memory t)) same.symm revents
  · by_cases zero : t.readReg64 .x2 = 0
    · have same : completion.memory t = updated := by rw [memory, if_pos zero]
      exact frame_same_memory (t := t.setMem updated)
        (u := returnFromTrap t completion.result (completion.memory t)) same.symm revents
    cases residual : completion.residual with
    | none =>
      have same : completion.memory t = updated := by rw [memory, if_neg zero, residual]; rfl
      exact frame_same_memory (t := t.setMem updated)
        (u := returnFromTrap t completion.result (completion.memory t)) same.symm revents
    | some duration =>
      obtain ⟨seconds, nanos⟩ := duration
      let first := (t.setMem updated).setMem (updated.write64 (localBase s + 208) seconds)
      have w₀ : ∀ j < 8, Writable s (localBase s + 208 + BitVec.ofNat 64 j) := by
        intro j fit
        exact ⟨frame s, by simp [writableRegions], local_span e (off := 208) (width := 8) (by decide) j fit⟩
      have f₀ : Frame s first := frame_write (t := t.setMem updated) revents _ _ w₀
      have w₁ : ∀ j < 8, Writable s (localBase s + (208 : Address) + 8 + BitVec.ofNat 64 j) := by
        intro j fit
        refine ⟨frame s, by simp [writableRegions], ?_⟩
        rw [BitVec.add_assoc (localBase s)]
        exact local_span e (off := 216) (width := 8) (by decide) j fit
      let last := first.setMem (first.mem.write64 (localBase s + (208 : Address) + 8) nanos)
      have f₁ : Frame s last := frame_write (t := first) f₀ _ nanos w₁
      have same : completion.memory t =
          (updated.write64 (localBase s + 208) seconds).write64 (localBase s + 208 + 8) nanos := by
        rw [memory, if_neg zero, residual, bounded]
        rfl
      have projected : last.mem = (returnFromTrap t completion.result (completion.memory t)).mem := by
        dsimp only [last, first, returnFromTrap, State.setMem, State.advancePC, State.writeReg64]
        exact same.symm
      exact frame_same_memory projected f₁

end Discv5.ShellReceive.ARM64.Linux
