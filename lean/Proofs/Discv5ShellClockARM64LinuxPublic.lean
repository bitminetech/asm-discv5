import Proofs.Discv5ShellClockARM64LinuxUnique

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

/-- Entropy contents and unrelated caller memory are private. Clock inputs,
public addresses, reply length and success are observable. -/
theorem touched_same (base : Address) (x y : List UInt8) (length : x.length = y.length) :
    x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) := by
  have xs : x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (x.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by
    rw [List.map_map]
    congr 1
  have ys : y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (y.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by
    rw [List.map_map]
    congr 1
  rw [xs, ys, List.zipIdx_map_snd, List.zipIdx_map_snd, length]

theorem canonical_public {s u : State} {clock other : Discv5.ShellNow.ARM64.Linux.Completion}
    {random more : RandomReply} (same : PublicEq s u clock other random more) :
    canonicalTrace s clock random = canonicalTrace u other more := by
  obtain ⟨pc, stack, output, rfl, size, success⟩ := same
  have childPublic : Discv5.ShellNow.ARM64.Linux.SamePublic clock clock (childEntry s) (childEntry u) := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [child_pc, child_pc, pc]
    · rw [child_stack, child_stack]
      simp only [frame, stack]
    · unfold Discv5.ShellNow.ARM64.Linux.continuation
      rw [child_link, child_link, pc]
  have childTrace := Discv5.ShellNow.ARM64.Linux.trace_public childPublic
  have touched := touched_same (destination u) random.bytes more.bytes size
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · simp [canonicalTrace, zero, prefixTrace, setupTrace, saveTrace, exitTrace, sitePC, frame, pc, stack, childTrace]
  · have traces : randomTrace s random = randomTrace u more := by
      simp only [randomTrace, pc, output]
      rw [touched]
    have statuses : statusTrace s random = statusTrace u more := by
      by_cases full : random.full
      · have otherFull := success.mp full
        simp [statusTrace, full, otherFull, pc]
      · have otherNot : ¬more.full := fun h => full (success.mpr h)
        simp [statusTrace, full, otherNot, pc]
    simp [canonicalTrace, zero, prefixTrace, setupTrace, saveTrace, returnTrace, sitePC, frame, pc, stack, childTrace, traces, statuses]

theorem public_trace (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s u t v : State} {clock other : Discv5.ShellNow.ARM64.Linux.Completion}
    {random more : RandomReply} {trace otherTrace : Transcript}
    (leftEntry : Entry s) (rightEntry : Entry u) (same : PublicEq s u clock other random more)
    (left : Completed s clock random t trace) (right : Completed u other more v otherTrace) : trace = otherTrace := by
  rw [trace_all callee leftEntry clock random left, trace_all callee rightEntry other more right]
  exact canonical_public same

theorem result_status (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s t : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {trace : Transcript} (run : Completed s clock random t trace) :
    t.readReg64 .x0 = if Discv5.ShellNow.reference clock.reply = 0#64 then 8#64
      else if random.full then 0#64 else 8#64 := by
  have result := (reference_all callee entry clock random run).1
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
  · simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero] using result
  · by_cases full : random.full
    · simp [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] at result ⊢
      exact result.1
    · simpa [Result, Discv5.ShellClock.RISCV64.Linux.reference, zero, full] using result

theorem public_status (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s u t v : State} {clock other : Discv5.ShellNow.ARM64.Linux.Completion}
    {random more : RandomReply} {trace otherTrace : Transcript}
    (leftEntry : Entry s) (rightEntry : Entry u) (same : PublicEq s u clock other random more)
    (left : Completed s clock random t trace) (right : Completed u other more v otherTrace) :
    t.readReg64 .x0 = v.readReg64 .x0 := by
  rw [result_status callee leftEntry clock random left, result_status callee rightEntry other more right, same.clock]
  by_cases full : random.full
  · have otherFull := same.success.mp full
    simp [full, otherFull]
  · have otherNot : ¬more.full := fun h => full (same.success.mpr h)
    simp [full, otherNot]

/-- Instruction observations and operand costs are public. The two Linux
operations' internal execution and waiting times are outside this bound. -/
theorem public_timing (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s u t v : State} {clock other : Discv5.ShellNow.ARM64.Linux.Completion}
    {random more : RandomReply} {trace otherTrace : Transcript}
    (leftEntry : Entry s) (rightEntry : Entry u) (same : PublicEq s u clock other random more)
    (left : Completed s clock random t trace) (right : Completed u other more v otherTrace)
    (cost childCost mul div) : modeledCost cost childCost mul div clock trace =
      modeledCost cost childCost mul div other otherTrace := by
  rw [public_trace callee leftEntry rightEntry same left right, same.clock]

end Discv5.ShellClock.ARM64.Linux
