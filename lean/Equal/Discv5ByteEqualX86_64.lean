import Requirements.Discv5ByteEqualX86_64
import Proofs.Discv5ByteEqualX86_64Replay

namespace Discv5.Requirements.ByteEqual.X86_64

open X86 Discv5.Baseline Discv5.Model.ByteEqual.X86_64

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

private theorem site_width : ∀ site : Fin 14, 0 < (instructionAt site).len := by
  decide +kernel

private theorem site_bound : ∀ site : Fin 14,
    offsets[site.val]! + (instructionAt site).len ≤ Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by
  decide +kernel

private theorem fetch_grant {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (site : Fin 14) (i : Nat) (inside : i < (instructionAt site).len) :
    (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      authority.exec (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      canonical (sitePC s.rip site + BitVec.ofNat 64 i) = true := by
  have siteLimit := site_bound site
  have contains : (codeExtent s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply in_region (codeExtent s) entry.codeExtentValid
    change _ < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
    omega
  exact ⟨contains, entry.codeExecutable _ contains⟩

private theorem loopCanonical {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    canonical (s.rip + 5#64) = true := by
  have canonicalSite := (fetch_grant entry 2 0 (site_width 2)).2.2
  change canonical (s.rip + 5#64 + 0#64) = true at canonicalSite
  simpa using canonicalSite

private theorem exitCanonical {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    canonical (s.rip + 29#64) = true := by
  have canonicalSite := (fetch_grant entry 11 0 (site_width 11)).2.2
  change canonical (s.rip + 29#64 + 0#64) = true at canonicalSite
  simpa using canonicalSite

private theorem completed {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    Completed s (executeCall s) (callSites (count s)) := by
  obtain ⟨run, _, _, returned, _⟩ := replay_returns s entry.loaded entry.running
    (loopCanonical entry) (exitCanonical entry) entry.returnCanonical
  exact ⟨run, returned⟩

private theorem post {authority : Authority} {s final : Cpu} {trace : List (Fin 14)}
    (entry : Entry authority s) (run : Completed s final trace) :
    trace = callSites (count s) ∧ trace.length = retirementBudget s ∧
      final.regs.rax = referenceResult s ∧ final.regs.rsp = stack s + 8#64 ∧
      final.ms = none ∧ SavedRegisters s final := by
  obtain ⟨expected, length, result, expectedPC, stackKept, _, live, rbx, rbp, r12, r13, r14, r15⟩ :=
    replay_returns s entry.loaded entry.running (loopCanonical entry) (exitCanonical entry) entry.returnCanonical
  obtain ⟨sameSites, sameFinal⟩ := run.1.completed_unique entry.returnOutside run.2 expected expectedPC
  rw [sameSites, sameFinal]
  exact ⟨rfl, length, result, stackKept, live, rbx, rbp, r12, r13, r14, r15⟩

private theorem StableMachineState.refl (s : Cpu) : StableMachineState s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem StableMachineState.trans {a b c : Cpu}
    (first : StableMachineState a b) (next : StableMachineState b c) :
    StableMachineState a c := by
  rcases first with ⟨memA, flagsA, xmmA, mmxA, mxcsrA, fsA, gsA, bitsA⟩
  rcases next with ⟨memB, flagsB, xmmB, mmxB, mxcsrB, fsB, gsB, bitsB⟩
  exact ⟨memB.trans memA, flagsB.trans flagsA, xmmB.trans xmmA, mmxB.trans mmxA, mxcsrB.trans mxcsrA,
    fsB.trans fsA, gsB.trans gsA, bitsB.trans bitsA⟩

private theorem halt_frame (s : Cpu) (error : MsErr) : StableMachineState s (s.halt error) := by
  cases h : s.ms <;> simp [StableMachineState, Cpu.halt, h]

private theorem ripChecked_frame (s : Cpu) (address : Val) :
    StableMachineState s (s.setRipChecked address) := by
  unfold Cpu.setRipChecked
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact halt_frame s _

private theorem jmp_frame (s : Cpu) (running : s.ms = none) (d : Val) (width : Nat) :
    StableMachineState s (step ⟨.jmp (.rel d), width⟩ s) := by
  change StableMachineState s (if s.stopped then s else
    s.setRipChecked (s.rip + BitVec.ofNat 64 width + d))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  exact ripChecked_frame s _

private theorem jz_frame (s : Cpu) (running : s.ms = none) (d : Val) (width : Nat) :
    StableMachineState s (step ⟨.jcc .e d, width⟩ s) := by
  change StableMachineState s (if s.stopped then s else
    if Cc.e.eval s.flags then s.setRipChecked (s.rip + BitVec.ofNat 64 width + d)
    else s.setRip (s.rip + BitVec.ofNat 64 width))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  split
  · exact ripChecked_frame s _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ret_frame (s : Cpu) (running : s.ms = none) (width : Nat) :
    StableMachineState s (step ⟨.ret, width⟩ s) := by
  change StableMachineState s (if s.stopped then s else
    if canonical (s.readMem .q (s.regs.get .rsp))
    then { s.setReg .q .rsp (s.regs.get .rsp + 8) with rip := s.readMem .q (s.regs.get .rsp) }
    else s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)"))
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact halt_frame s _

set_option linter.unusedSimpArgs false in
private theorem site_frame (site : Fin 14) (s : Cpu) (running : s.ms = none) :
    StableMachineState s (retire site s) := by
  have form : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
      site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
      site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 := by omega
  unfold retire instructionAt
  rcases form with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [congrArg (fun i => instructions[i]!) h]
  case inr.inr.inr.inl => exact jz_frame s running 19 2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact jmp_frame s running (-24#64) 2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => exact ret_frame s running 1
  all_goals
    simp [StableMachineState, instructions, step, Cpu.stopped, Op.lockIllegal, running,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Flags.logic, Flags.fromResult, Flags.inc, Flags.dec,
      Oracle.draw]

private theorem prefix_matches {base link : Address} {s final reached : Cpu}
    {trace suffix : List (Fin 14)} (outside : ∀ site : Fin 14, link ≠ sitePC base site)
    (call : Replay base s trace final) (execution : Replay base s suffix reached)
    (returned : final.rip = link) (alive : final.ms = none) :
    suffix.length ≤ trace.length ∧ StableMachineState s reached ∧ reached.ms = none := by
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

private theorem prefix_info {authority : Authority} {s reached : Cpu} {trace : List (Fin 14)}
    (entry : Entry authority s) (execution : Replay s.rip s trace reached) :
    trace.length ≤ retirementBudget s ∧ StableMachineState s reached ∧ reached.ms = none := by
  have expected := completed entry
  obtain ⟨_, length, _, _, live, _⟩ := post entry expected
  rw [← length]
  exact prefix_matches entry.returnOutside expected.1 execution expected.2 live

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

private theorem reads_post {authority : Authority} {s final : Cpu} {trace : List (Fin 14)}
    (entry : Entry authority s) (run : Completed s final trace) :
    dataReads s trace = expectedReads (left s) (right s) (stack s) (count s) := by
  rw [(post entry run).1]
  exact replay_data_reads s entry.loaded entry.running (loopCanonical entry) (exitCanonical entry)

private theorem traces_agree {authorityA authorityB : Authority} {a b af bf : Cpu}
    {x y : List (Fin 14)} (leftEntry : Entry authorityA a) (rightEntry : Entry authorityB b)
    (samePublic : PublicEq a b) (runA : Completed a af x) (runB : Completed b bf y) :
    x = y ∧ dataReads a x = dataReads b y := by
  obtain ⟨_, l, r, n, stackEq, _⟩ := samePublic
  constructor
  · rw [(post leftEntry runA).1, (post rightEntry runB).1, n]
  · rw [reads_post leftEntry runA, reads_post rightEntry runB, l, r, n, stackEq]

private theorem reference_agrees {authority : Authority} {a b : Cpu}
    (entry : Entry authority a) (agreement : LeaseAgreement a b) :
    referenceResult a = referenceResult b := by
  obtain ⟨⟨_, leftEq, rightEq, countEq, _, _⟩, memory⟩ := agreement
  have leftBytes (i : Nat) (inside : i < count a) :
      a.mem.read (left a + BitVec.ofNat 64 i) = b.mem.read (left a + BitVec.ofNat 64 i) :=
    memory _ (.inl (in_region (leftExtent a) entry.leftExtentValid i inside))
  have rightBytes (i : Nat) (inside : i < count a) :
      a.mem.read (right a + BitVec.ofNat 64 i) = b.mem.read (right a + BitVec.ofNat 64 i) :=
    memory _ (.inr (in_region (rightExtent a) entry.rightExtentValid i inside))
  have comparisons :
      ((List.range (count a)).all (fun i =>
        a.mem.read (left a + BitVec.ofNat 64 i) == a.mem.read (right a + BitVec.ofNat 64 i))) =
      ((List.range (count a)).all (fun i =>
        b.mem.read (left a + BitVec.ofNat 64 i) == b.mem.read (right a + BitVec.ofNat 64 i))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h i inside
      rw [← leftBytes i inside, ← rightBytes i inside]
      exact h i inside
    · intro h i inside
      rw [leftBytes i inside, rightBytes i inside]
      exact h i inside
  unfold referenceResult Reference.byteEqual
  rw [← leftEq, ← rightEq, ← countEq, comparisons]

theorem verified : Expected where
  reference _ _ _ _ entry run := (post entry run).2.2.1
  abi _ _ _ _ entry run := by
    obtain ⟨_, _, _, rsp, _, registers⟩ := post entry run
    exact ⟨run.2, rsp, registers, (prefix_info entry run.1).2.1⟩
  memorySafety _ _ entry := by
    refine ⟨?_, ?_⟩
    · intro _ _ execution
      obtain ⟨_, frame, live⟩ := prefix_info entry execution
      exact ⟨frame.1, live⟩
    · intro _ trace run
      refine ⟨reads_post entry run, ?_, fun site _ i inside => fetch_grant entry site i inside⟩
      intro read found
      rw [reads_post entry run] at found
      exact permitted_read entry read found
  termination _ _ entry := by
    have run := completed entry
    exact ⟨⟨_, _, run, (post entry run).2.1⟩,
      fun _ _ execution => (prefix_info entry execution).1⟩
  concurrency _ _ _ _ _ _ _ _ leftEntry rightEntry agreement leftRun rightRun := by
    have leftFrame := (prefix_info leftEntry leftRun.1).2.1
    have rightFrame := (prefix_info rightEntry rightRun.1).2.1
    exact ⟨leftFrame.1, rightFrame.1,
      (post leftEntry leftRun).2.2.1.trans
        ((reference_agrees leftEntry agreement).trans (post rightEntry rightRun).2.2.1.symm)⟩
  publicTrace _ _ _ _ _ _ _ _ := traces_agree
  disclosure _ _ _ _ _ _ _ _ leftEntry rightEntry disclosed leftRun rightRun := by
    obtain ⟨sites, addresses⟩ := traces_agree leftEntry rightEntry disclosed.1 leftRun rightRun
    exact ⟨sites, addresses,
      (post leftEntry leftRun).2.2.1.trans (disclosed.2.trans (post rightEntry rightRun).2.2.1.symm),
      (prefix_info leftEntry leftRun.1).2.1.1, (prefix_info rightEntry rightRun.1).2.1.1⟩
  timing := by
    refine ⟨by decide +kernel, ?_⟩
    intro model _ _ a b _ _ x y leftEntry rightEntry samePublic leftRun rightRun
    obtain ⟨sites, addresses⟩ := traces_agree leftEntry rightEntry samePublic leftRun rightRun
    unfold timingCost
    rw [addresses, sites, samePublic.1]
  effects _ _ _ _ entry execution := (prefix_info entry execution).2.1

end Discv5.Requirements.ByteEqual.X86_64

namespace X86_64.discv5_equal

theorem equal : Discv5.Requirements.ByteEqual.X86_64.Expected :=
  Discv5.Requirements.ByteEqual.X86_64.verified

end X86_64.discv5_equal
