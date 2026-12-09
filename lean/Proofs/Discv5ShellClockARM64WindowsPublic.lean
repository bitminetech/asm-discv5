import Proofs.Discv5ShellClockARM64WindowsOutput

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def canonicalImport (s : State) (rngAPI : Address) (reply : RandomCompletion) : List Observation :=
  [⟨sitePC (importPC s.pc) 0, none, none, none⟩,
   ⟨sitePC (importPC s.pc) 1, some (slot s.pc, 8), none, none⟩,
   ⟨sitePC (importPC s.pc) 2, none, none, none⟩, ⟨rngAPI, none, none, some (expectedRandom s reply)⟩]

theorem import_trace_public {s child : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child)
    (rngAPI : Address) (reply : RandomCompletion) :
    importTrace s.pc rngAPI reply (callRandom s child) = canonicalImport s rngAPI reply := by
  have pointer := ready_pointer (s := s) abi
  have args := random_arguments (storedTime s child)
  have first : (callRandom s child).readReg64 .x0 = 0#64 := args.1
  have third : (callRandom s child).readReg64 .x2 = 32#64 := args.2.2.1
  have fourth : (callRandom s child).readReg64 .x3 = 2#64 := args.2.2.2
  have event : rngEvent reply (importedCall s.pc rngAPI (callRandom s child)) =
      ⟨rngAPI, none, none, some (expectedRandom s reply)⟩ := by
    unfold rngEvent expectedRandom
    change (⟨rngAPI, none, none, some ⟨(callRandom s child).readReg64 .x0,
      (callRandom s child).readReg64 .x1, (callRandom s child).readReg64 .x2, (callRandom s child).readReg64 .x3,
      reply.bytes.zipIdx.map (fun (_, i) => (callRandom s child).readReg64 .x1 + BitVec.ofNat 64 i)⟩⟩ : Observation) = _
    rw [first, pointer, third, fourth]
    rfl
  simp only [importTrace, canonicalImport, event]

def canonicalTrace (s : State) (clockAPI rngAPI : Address) (reply : RandomCompletion) : Transcript :=
  ⟨prefixTrace s, Discv5.ShellNow.ARM64.System.trace .windows clockAPI (childEntry s),
   ([⟨sitePC s.pc 8, none, none, none⟩, ⟨sitePC s.pc 9, none, some (destination s, 8), none⟩,
     ⟨sitePC s.pc 10, none, none, none⟩, ⟨sitePC s.pc 11, none, none, none⟩,
     ⟨sitePC s.pc 12, none, none, none⟩, ⟨sitePC s.pc 13, none, none, none⟩,
     ⟨sitePC s.pc 14, none, none, none⟩] ++ canonicalImport s rngAPI reply) ++ statusTrace s reply ++ returnTrace s⟩

theorem trace_all (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (reply : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock reply t trace) :
    trace = canonicalTrace s clockAPI rngAPI reply := by
  obtain ⟨child, events, actual, done, abi, result, canonical, status, pc, sp, _restored, bound, afterBound, before, childTrace, after⟩ :=
    complete_run callee entry clock reply
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  have canonicalChild := Discv5.ShellNow.ARM64.System.execute clock (checked_child_entry entry)
  rw [child_pc, Discv5.ShellNow.ARM64.System.continuation, child_link] at canonicalChild
  have clockEq := (done.unique canonicalChild).2
  rw [import_trace_public abi] at after
  cases trace
  simp_all [canonicalTrace]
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

theorem canonical_public {s u : State} {clockAPI otherClock rngAPI otherRng : Address}
    {random more : RandomCompletion} (same : PublicEq s u clockAPI otherClock rngAPI otherRng random more) :
    canonicalTrace s clockAPI rngAPI random = canonicalTrace u otherClock otherRng more := by
  obtain ⟨pc, stack, output, rfl, rfl, size, success⟩ := same
  have childPublic : Discv5.ShellNow.ARM64.System.SamePublic clockAPI clockAPI (childEntry s) (childEntry u) := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · rw [child_pc, child_pc, pc]
    · rw [child_stack, child_stack]
      simp only [frame, stack]
    · unfold Discv5.ShellNow.ARM64.System.continuation
      rw [child_link, child_link, pc]
  have childTrace := Discv5.ShellNow.ARM64.System.trace_public (target := .windows) childPublic
  have touched := touched_same (destination u) random.bytes more.bytes size
  have imports : canonicalImport s rngAPI random = canonicalImport u rngAPI more := by
    simp only [canonicalImport, expectedRandom, pc, output]
    rw [touched]
  have statuses : statusTrace s random = statusTrace u more := by
    by_cases zero : random.status = 0#32
    · have otherZero := success.mp zero
      simp [statusTrace, zero, otherZero, pc]
    · have otherNot : more.status ≠ 0#32 := fun h => zero (success.mpr h)
      simp [statusTrace, zero, otherNot, pc]
  simp [canonicalTrace, prefixTrace, setupTrace, saveTrace, returnTrace, sitePC, frame, pc, stack,
    output, childTrace, imports, statuses]

theorem public_trace (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {s u t v : State} {clockAPI otherClock rngAPI otherRng : Address}
    {clock other : Discv5.ShellNow.ARM64.System.Completion} {random more : RandomCompletion}
    {trace otherTrace : Transcript} (leftEntry : Entry clockAPI rngAPI s) (rightEntry : Entry otherClock otherRng u)
    (same : PublicEq s u clockAPI otherClock rngAPI otherRng random more)
    (left : Completed s clockAPI rngAPI clock random t trace)
    (right : Completed u otherClock otherRng other more v otherTrace) : trace = otherTrace := by
  rw [trace_all callee leftEntry clock random left, trace_all callee rightEntry other more right]
  exact canonical_public same

theorem public_status (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {s u t v : State} {clockAPI otherClock rngAPI otherRng : Address}
    {clock other : Discv5.ShellNow.ARM64.System.Completion} {random more : RandomCompletion}
    {trace otherTrace : Transcript} (leftEntry : Entry clockAPI rngAPI s) (rightEntry : Entry otherClock otherRng u)
    (same : PublicEq s u clockAPI otherClock rngAPI otherRng random more)
    (left : Completed s clockAPI rngAPI clock random t trace)
    (right : Completed u otherClock otherRng other more v otherTrace) : t.readReg64 .x0 = v.readReg64 .x0 := by
  rw [(reference_all callee leftEntry clock random left).1, (reference_all callee rightEntry other more right).1]
  by_cases zero : random.status = 0#32
  · simp [zero, same.success.mp zero]
  · have otherNot : more.status ≠ 0#32 := fun h => zero (same.success.mpr h)
    simp [zero, otherNot]

end Discv5.ShellClock.ARM64.Windows
