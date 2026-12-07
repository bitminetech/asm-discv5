import Requirements.Discv5PrefixEqualX86_64
import Proofs.Discv5PrefixEqualX86_64Call

namespace Discv5.Requirements.PrefixEqual.X86_64

open X86 Discv5.Baseline
open Discv5.Model.PrefixEqual.X86_64 hiding bits

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem in_region (r : Region) (valid : r.Valid) (i : Nat) (bound : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have endAddress : r.base.toNat + i < 2 ^ 64 := by omega
  have offset : i < 2 ^ 64 := by omega
  have address : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt endAddress]
  change r.base.toNat ≤ _ ∧ _ < r.base.toNat + r.size
  rw [address]
  omega

private theorem site_width : ∀ site : Fin 24, 0 < (instructionAt site).len := by
  decide +kernel

private theorem site_bound : ∀ site : Fin 24,
    offsets[site.val]! + (instructionAt site).len ≤ Discv5.Model.PrefixEqual.Image.x86_64Bytes.length := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 24) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have siteLimit := site_bound site
  have contains : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply in_region (codeExtent s) entry.codeExtentValid
    change _ < Discv5.Model.PrefixEqual.Image.x86_64Bytes.length
    omega
  exact ⟨contains, entry.codeExecutable _ contains⟩

private theorem canonical_site {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 24) : canonical (sitePC s.rip site) = true := by
  simpa using (fetch_grant entry site 0 (site_width site)).2.2

private theorem witnessed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    ∃ final, Completed s final (callSites (bits s)) ∧
      Result s final (dataMatches s (bits s / 8) (bits s % 8)) ∧
      dataReads s (callSites (bits s)) = expectedReads (left s) (right s) (stack s) (count s) := by
  obtain ⟨final, run, result, reads⟩ := replay s entry.loaded entry.running
    (canonical_site entry 11) (canonical_site entry 1) (canonical_site entry 20) entry.returnCanonical
  exact ⟨final, ⟨run, result.returned⟩, result, reads⟩

private theorem post {authority : Authority} {s final : Cpu} {trace : List (Fin 24)}
    (entry : Entry authority s) (run : Completed s final trace) :
    trace = callSites (bits s) ∧ trace.length = retirementBudget s ∧
      final.regs.rax = referenceResult s ∧ final.regs.rsp = stack s + 8#64 ∧
      final.ms = none := by
  obtain ⟨expected, expectedRun, result, _⟩ := witnessed entry
  obtain ⟨sameSites, sameFinal⟩ := run.1.completed_unique entry.returnOutside run.2 expectedRun.1 expectedRun.2
  rw [sameSites, sameFinal]
  exact ⟨rfl, call_length _, result_eq_reference s expected result, result.stack, result.live⟩

private def Frame (a b : Cpu) : Prop := StableMachineState a b ∧ SavedRegisters a b

private theorem Frame.refl (s : Cpu) : Frame s s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem Frame.trans {a b c : Cpu}
    (first : Frame a b) (next : Frame b c) :
    Frame a c := by
  rcases first with ⟨⟨memA, flagsA, xmmA, mmxA, mxcsrA, fsA, gsA, bitsA⟩, rbxA, rbpA, r12A, r13A, r14A, r15A⟩
  rcases next with ⟨⟨memB, flagsB, xmmB, mmxB, mxcsrB, fsB, gsB, bitsB⟩, rbxB, rbpB, r12B, r13B, r14B, r15B⟩
  exact ⟨⟨memB.trans memA, flagsB.trans flagsA, xmmB.trans xmmA, mmxB.trans mmxA, mxcsrB.trans mxcsrA,
    fsB.trans fsA, gsB.trans gsA, bitsB.trans bitsA⟩,
    rbxB.trans rbxA, rbpB.trans rbpA, r12B.trans r12A, r13B.trans r13A, r14B.trans r14A, r15B.trans r15A⟩

private theorem halt_frame (s : Cpu) (error : MsErr) : Frame s (s.halt error) := by
  cases h : s.ms <;> simp [Frame, StableMachineState, SavedRegisters, Cpu.halt, h]

private theorem ripChecked_frame (s : Cpu) (address : Val) :
    Frame s (s.setRipChecked address) := by
  unfold Cpu.setRipChecked
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact halt_frame s _

private theorem jmp_frame (s : Cpu) (running : s.ms = none) (d : Val) (width : Nat) :
    Frame s (step ⟨.jmp (.rel d), width⟩ s) := by
  change Frame s (if s.stopped then s else
    s.setRipChecked (s.rip + BitVec.ofNat 64 width + d))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  exact ripChecked_frame s _

private theorem jcc_frame (s : Cpu) (running : s.ms = none) (condition : Cc) (d : Val) (width : Nat) :
    Frame s (step ⟨.jcc condition d, width⟩ s) := by
  change Frame s (if s.stopped then s else
    if condition.eval s.flags then s.setRipChecked (s.rip + BitVec.ofNat 64 width + d)
    else s.setRip (s.rip + BitVec.ofNat 64 width))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  split
  · exact ripChecked_frame s _
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem ret_frame (s : Cpu) (running : s.ms = none) (width : Nat) :
    Frame s (step ⟨.ret, width⟩ s) := by
  change Frame s (if s.stopped then s else
    if canonical (s.readMem .q (s.regs.get .rsp))
    then { s.setReg .q .rsp (s.regs.get .rsp + 8) with rip := s.readMem .q (s.regs.get .rsp) }
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)"))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact halt_frame s _

set_option linter.unusedSimpArgs false in
private theorem site_frame (site : Fin 24) (s : Cpu) (running : s.ms = none) :
    Frame s (retire site s) := by
  have form : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨
      site.val = 4 ∨ site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨
      site.val = 8 ∨ site.val = 9 ∨ site.val = 10 ∨ site.val = 11 ∨
      site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨ site.val = 15 ∨
      site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
      site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 := by omega
  unfold retire instructionAt
  rcases form with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [congrArg (fun i => instructions[i]!) h]
  case inr.inr.inl => exact jcc_frame s running .b 25 2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact jmp_frame s running (-31#64) 2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact jcc_frame s running .e 22 2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => exact ret_frame s running 1
  all_goals
    simp [Frame, SavedRegisters, StableMachineState, instructions, step, Cpu.stopped, Op.lockIllegal, running,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.set, Flags.logic, Flags.fromResult,
      Flags.inc, Flags.dec, Flags.sub, Flags.add, Oracle.draw] <;>
      split <;> (first | rfl | simp [Regs.set])
  delta Flags.shiftFlags Flags.fromResult
  rfl

private theorem prefix_matches {base link : Address} {s final reached : Cpu}
    {trace suffix : List (Fin 24)} (outside : ∀ site : Fin 24, link ≠ sitePC base site)
    (call : Replay base s trace final) (execution : Replay base s suffix reached)
    (returned : final.rip = link) (alive : final.ms = none) :
    suffix.length ≤ trace.length ∧ Frame s reached ∧ reached.ms = none := by
  induction call generalizing reached suffix with
  | done s =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, .refl s, alive⟩
    | next site here => exact False.elim (outside site (returned.symm.trans here))
  | @next s final trace site here running fetched tail ih =>
    cases execution with
    | done => exact ⟨Nat.zero_le _, .refl s, running⟩
    | next otherSite _ _ otherFetch otherTail =>
      have same := Option.some.inj (fetched.symm.trans otherFetch)
      have nextEq : retire site s = retire otherSite s := congrArg (fun i => step i s) same
      obtain ⟨bound, kept, live⟩ := ih (nextEq.symm ▸ otherTail) returned alive
      exact ⟨Nat.succ_le_succ bound, (site_frame site s running).trans kept, live⟩

private theorem prefix_info {authority : Authority} {s reached : Cpu} {trace : List (Fin 24)}
    (entry : Entry authority s) (execution : Replay s.rip s trace reached) :
    trace.length ≤ retirementBudget s ∧ Frame s reached ∧ reached.ms = none := by
  obtain ⟨final, expected, result, _⟩ := witnessed entry
  rw [← (post entry expected).2.1]
  exact prefix_matches entry.returnOutside expected.1 execution expected.2 result.live

private theorem permitted_read {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (event : DataRead)
    (observed : event ∈ expectedReads (left s) (right s) (stack s) (count s)) :
    ReadAllowed authority s event := by
  unfold expectedReads at observed
  rcases List.mem_append.mp observed with input | stackRead
  · obtain ⟨i, inRange, which⟩ := List.mem_flatMap.mp input
    have bound := List.mem_range.mp inRange
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with equality | equality
    · subst event
      have contains := in_region (leftExtent s) entry.leftExtentValid i bound
      exact ⟨.inl contains, entry.leftReadable _ contains⟩
    · subst event
      have contains := in_region (rightExtent s) entry.rightExtentValid i bound
      exact ⟨.inr contains, entry.rightReadable _ contains⟩
  · rw [List.mem_singleton] at stackRead
    subst event
    refine ⟨rfl, fun i inside => ?_⟩
    have contains := in_region (stackExtent s) entry.stackExtentValid i inside
    exact ⟨contains, entry.stackReadable _ contains⟩

private theorem reads_post {authority : Authority} {s final : Cpu} {trace : List (Fin 24)}
    (entry : Entry authority s) (run : Completed s final trace) :
    dataReads s trace = expectedReads (left s) (right s) (stack s) (count s) := by
  rw [(post entry run).1]
  obtain ⟨_, _, _, reads⟩ := witnessed entry
  exact reads

private theorem traces_agree {authorityA authorityB : Authority} {a b af bf : Cpu}
    {x y : List (Fin 24)} (leftEntry : Entry authorityA a) (rightEntry : Entry authorityB b)
    (samePublic : PublicEq a b) (runA : Completed a af x) (runB : Completed b bf y) :
    x = y ∧ dataReads a x = dataReads b y := by
  obtain ⟨_, l, r, n, stackEq, _⟩ := samePublic
  constructor
  · rw [(post leftEntry runA).1, (post rightEntry runB).1, n]
  · rw [reads_post leftEntry runA, reads_post rightEntry runB, l, r, stackEq]
    simp [count, n]

private theorem reference_agrees {authority : Authority} {a b : Cpu}
    (entry : Entry authority a) (agreement : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, leftEq, rightEq, bitsEq, _, _⟩, memory⟩ := agreement
  have leftBytes (i : Nat) (inside : i < count a) :
      a.mem.read (left a + BitVec.ofNat 64 i) = b.mem.read (left a + BitVec.ofNat 64 i) :=
    memory _ (.inl (in_region (leftExtent a) entry.leftExtentValid i inside))
  have rightBytes (i : Nat) (inside : i < count a) :
      a.mem.read (right a + BitVec.ofNat 64 i) = b.mem.read (right a + BitVec.ofNat 64 i) :=
    memory _ (.inr (in_region (rightExtent a) entry.rightExtentValid i inside))
  have comparisons :
      ((List.range (bits a / 8)).all (fun i =>
        a.mem.read (left a + BitVec.ofNat 64 i) == a.mem.read (right a + BitVec.ofNat 64 i))) =
      ((List.range (bits a / 8)).all (fun i =>
        b.mem.read (left a + BitVec.ofNat 64 i) == b.mem.read (right a + BitVec.ofNat 64 i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    have extent (i : Nat) (inside : i < bits a / 8) : i < count a := by
      simp only [count, Reference.prefixBytes]
      omega
    constructor
    · intro h i inside
      rw [← leftBytes i (extent i inside), ← rightBytes i (extent i inside)]
      exact h i inside
    · intro h i inside
      rw [leftBytes i (extent i inside), rightBytes i (extent i inside)]
      exact h i inside
  unfold referenceResult Reference.prefixEqual Reference.byteEqual
  rw [← leftEq, ← rightEq, ← bitsEq, comparisons]
  by_cases whole : bits a % 8 = 0
  · simp [whole]
  · have inside : bits a / 8 < count a := by simp [count, Reference.prefixBytes, whole]
    simp only [leftBytes _ inside, rightBytes _ inside]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.2.1
  abi _ _ _ _ entry run := by
    obtain ⟨_, _, _, rsp, _⟩ := post entry run
    have frame := (prefix_info entry run.1).2.1
    exact ⟨run.2, rsp, frame.2, frame.1⟩
  memorySafety _ _ entry := by
    refine ⟨?_, ?_⟩
    · intro _ _ execution
      obtain ⟨_, frame, live⟩ := prefix_info entry execution
      exact ⟨frame.1.1, live⟩
    · intro _ trace run
      refine ⟨reads_post entry run, ?_, fun site _ i inside => fetch_grant entry site i inside⟩
      intro read found
      rw [reads_post entry run] at found
      exact permitted_read entry read found
  termination _ _ entry := by
    obtain ⟨_, run, _, _⟩ := witnessed entry
    exact ⟨⟨_, _, run, (post entry run).2.1⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ _ _ leftEntry rightEntry agreement leftRun rightRun := by
    have leftFrame := (prefix_info leftEntry leftRun.1).2.1
    have rightFrame := (prefix_info rightEntry rightRun.1).2.1
    exact ⟨leftFrame.1.1, rightFrame.1.1,
      (post leftEntry leftRun).2.2.1.trans
        ((reference_agrees leftEntry agreement).trans (post rightEntry rightRun).2.2.1.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ leftEntry rightEntry disclosed leftRun rightRun := by
    obtain ⟨sites, addresses⟩ := traces_agree leftEntry rightEntry disclosed.1 leftRun rightRun
    exact ⟨sites, addresses,
      (post leftEntry leftRun).2.2.1.trans (disclosed.2.trans (post rightEntry rightRun).2.2.1.symm),
      (prefix_info leftEntry leftRun.1).2.1.1.1, (prefix_info rightEntry rightRun.1).2.1.1.1⟩
  timing := by
    refine ⟨by decide +kernel, ?_⟩
    intro model _ _ a b _ _ x y leftEntry rightEntry samePublic leftRun rightRun
    obtain ⟨sites, addresses⟩ := traces_agree leftEntry rightEntry samePublic leftRun rightRun
    unfold timingCost
    rw [addresses, sites, samePublic.1]
  effects _ _ _ _ entry execution := (prefix_info entry execution).2.1.1

end Discv5.Requirements.PrefixEqual.X86_64

namespace X86_64.discv5_prefix_equal

theorem equal : Discv5.Requirements.PrefixEqual.X86_64.Expected :=
  Discv5.Requirements.PrefixEqual.X86_64.verified

end X86_64.discv5_prefix_equal
