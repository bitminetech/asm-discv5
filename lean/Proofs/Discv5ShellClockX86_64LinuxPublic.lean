import Proofs.Discv5ShellClockX86_64LinuxConcurrency

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem before_public {g h : Grants} {s u : Cpu} (left : Entry g s) (right : Entry h u)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) : beforeExpected s = beforeExpected u := by
  have f := prepared_facts left
  have k := prepared_facts right
  have o6 (q : Cpu) : observe (afterPush q 6) 6 = ⟨(afterPush q 6).rip, 4, none, none, none⟩ := rfl
  have o7 (q : Cpu) : observe (allocated q) 7 = ⟨(allocated q).rip, 3, none, none, none⟩ := rfl
  have o8 (q : Cpu) : observe (savedOutput q) 8 = ⟨(savedOutput q).rip, 5, none, none, none⟩ := rfl
  simp only [beforeExpected, o6, o7, o8]
  have p6 : (afterPush s 6).rip = (afterPush u 6).rip := by change s.rip + _ = u.rip + _; rw [pc]
  have p7 : (allocated s).rip = (allocated u).rip := by change s.rip + 14#64 = u.rip + 14#64; rw [pc]
  have p8 : (savedOutput s).rip = (savedOutput u).rip := by rw [f.2.2.2.2.1, k.2.2.2.2.1]; simp [pcAt, pc]
  rw [p6, p7, p8]
  simp [prologueTrace, prologueEvent, spillAddress, pc, sp]

theorem touched_public (base : Val) (x y : List UInt8) (length : x.length = y.length) :
    x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) := by
  have xs : x.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (x.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by rw [List.map_map]; congr 1
  have ys : y.zipIdx.map (fun (_, n) => base + 8#64 + BitVec.ofNat 64 n) =
      (y.zipIdx.map Prod.snd).map (fun n => base + 8#64 + BitVec.ofNat 64 n) := by rw [List.map_map]; congr 1
  rw [xs, ys, List.zipIdx_map_snd, List.zipIdx_map_snd, length]

theorem after_public {s u : Cpu} {c : ClockCompletion} {r q : RandomCompletion}
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (dest : output s = output u)
    (length : r.reply.bytes.length = q.reply.bytes.length) (success : r.reply.full ↔ q.reply.full) :
    (if Discv5.ShellNow.reference c.reply = 0#64 then zeroExpected s else positiveExpected s r) =
    (if Discv5.ShellNow.reference c.reply = 0#64 then zeroExpected u else positiveExpected u q) := by
  have touched := touched_public (output u) r.reply.bytes q.reply.bytes length
  have random : expectedRandom s r = expectedRandom u q := by
    simp only [expectedRandom, dest]
    rw [touched]
  by_cases full : r.reply.full
  · have other := success.mp full
    simp [zeroExpected, positiveExpected, returnExpected, popExpected, spillAddress, pc, sp, dest, random, full, other]
  · have other : ¬ q.reply.full := fun h => full (success.mpr h)
    simp [zeroExpected, positiveExpected, returnExpected, popExpected, spillAddress, pc, sp, dest, random, full, other]

theorem public_trace {g h : Grants} {s u t v : Cpu} {c d : ClockCompletion}
    {r q : RandomCompletion} {trace other : Transcript} (leftEntry : Entry g s) (rightEntry : Entry h u)
    (same : PublicEq s u c d r q) (left : Completed s c r t trace) (right : Completed u d q v other) :
    trace = other := by
  obtain ⟨pc, sp, dest, rfl, size, success⟩ := same
  have caller1 := completed_traces leftEntry c r left
  have caller2 := completed_traces rightEntry c q right
  obtain ⟨child, childDone⟩ := completed_clock leftEntry c r left
  obtain ⟨otherChild, otherDone⟩ := completed_clock rightEntry c q right
  have pubEq : Discv5.ShellNow.X86_64.Linux.PublicEq (childEntry s) (childEntry u) c c := by
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [child_pc, child_pc, pc]
    · rw [child_stack leftEntry, child_stack rightEntry]
      simp [spillAddress, sp]
    · rw [child_continuation leftEntry, child_continuation rightEntry, pc]
  have childTrace := X86_64.Linux.discv5_shell_now.equal.publicTrace g h c c
    (childEntry s) (childEntry u) child otherChild trace.clock other.clock
    (child_entry leftEntry) (child_entry rightEntry) pubEq childDone otherDone
  have beforeEq : trace.before = other.before := by
    rw [caller1.1, caller2.1, before_public leftEntry rightEntry pc sp]
  have afterEq : trace.after = other.after := by
    rw [caller1.2, caller2.2, after_public pc sp dest size success]
  cases trace with
  | mk a1 b1 c1 =>
    cases other with
    | mk a2 b2 c2 =>
      change a1 = a2 at beforeEq
      change b1 = b2 at childTrace
      change c1 = c2 at afterEq
      cases beforeEq
      cases childTrace
      cases afterEq
      rfl

end Discv5.ShellClock.X86_64.Linux
