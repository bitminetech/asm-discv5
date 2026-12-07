import Proofs.Discv5ActionARM64Run

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline

theorem canonical_public {s t : State} (visible : SamePublic s t) : canonicalTrace s = canonicalTrace t := by
  obtain ⟨pc, sp, _, scratch, buffer, capacity, count, size⟩ := visible
  have output : output s = output t := by simp only [output, buffer, count]
  have slots : (frame s).base = (frame t).base := by simp only [frame, sp]
  have countField : countField s = countField t := by simp only [countField, buffer]
  have available : available s = available t := by simp only [available, capacity, count]
  have saved (n : Nat) : saveTrace s n = saveTrace t n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [saveTrace, slots, pc, ih]
  have restored (n : Nat) : restoreTrace s n = restoreTrace t n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [restoreTrace, restoreEvent, pc, slots, ih]
  have pre : preludeTrace s = preludeTrace t := by
    simp only [preludeTrace, setupTrace, loadTrace, saved, plain, pc, slots, scratch, countField, buffer]
  have reserve : reserveTrace s = reserveTrace t := by simp only [reserveTrace, plain, countField, pc]
  have body : emitTrace s = emitTrace t := by simp only [emitTrace, plain, output, pc]
  have finish : returnTrace s = returnTrace t := by simp only [returnTrace, restored, plain, slots, pc]
  simp only [canonicalTrace, available, size, pre, reserve, body, output, finish, pc]

theorem returned_public {s t : State} (visible : SamePublic s t) : returnValue s = returnValue t := by
  obtain ⟨_, _, _, _, buffer, capacity, count, size⟩ := visible
  simp only [returnValue, available, output, buffer, capacity, count, size]

theorem canonical_length (s : State) : (canonicalTrace s).length ≤ 39 + 4 * size s := by
  by_cases fits : size s ≤ available s
  · rw [canonicalTrace, if_pos fits]
    have bounds := Discv5.Zero.ARM64.callTrace_length (childBase s.pc) (output s) (size s)
    change 35 + (Discv5.Zero.ARM64.callTrace (childBase s.pc) (output s) (size s)).length ≤ 39 + 4 * size s
    omega
  · rw [canonicalTrace, if_neg fits]
    change 25 ≤ 39 + 4 * size s
    omega

end Discv5.Action.ARM64
