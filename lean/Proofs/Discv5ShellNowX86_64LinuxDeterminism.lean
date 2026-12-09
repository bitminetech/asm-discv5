import Proofs.Discv5ShellNowX86_64LinuxSuccessFinish

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

theorem Replay.prefix {c : ClockCompletion} {base stack stop : Val}
    {s final mid : Cpu} {full pre : List Observation}
    (run : Replay c base stack stop s full final) (returned : final.rip = stop)
    (initial : Replay c base stack stop s pre mid) :
    ∃ tail, full = pre ++ tail ∧ Replay c base stack stop mid tail final := by
  induction run generalizing mid pre with
  | done s =>
    cases initial with
    | done => exact ⟨[], rfl, .done _⟩
    | ordinary i insn live inside => exact (inside returned).elim
    | clock live inside => exact (inside returned).elim
  | ordinary i insn live inside pc guard bytes decoded retired _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .ordinary i insn live inside pc guard bytes decoded retired (by assumption)⟩
    | ordinary j other liveJ insideJ pcJ guardJ bytesJ decodedJ retiredJ tailJ =>
      have aligned : i = j := slot_pc_unique (pc.symm.trans pcJ)
      subst j
      have same : insn = other := by
        have eq := decoded.symm.trans decodedJ
        cases eq
        rfl
      subst other
      rw [retired] at retiredJ
      cases retiredJ
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (_ :: ·) eq, remaining⟩
    | clock liveJ insideJ pcJ =>
      exact (guard (slot_pc_unique (pc.symm.trans pcJ))).elim
  | clock live inside pc bytes decoded number clockId buffer _ ih =>
    cases initial with
    | done => exact ⟨_, rfl, .clock live inside pc bytes decoded number clockId buffer (by assumption)⟩
    | ordinary j other liveJ insideJ pcJ guardJ =>
      exact (guardJ (slot_pc_unique (pcJ.symm.trans pc))).elim
    | clock liveJ insideJ pcJ bytesJ decodedJ numberJ clockJ bufferJ tailJ =>
      obtain ⟨rest, eq, remaining⟩ := ih returned tailJ
      exact ⟨rest, congrArg (_ :: ·) eq, remaining⟩

theorem Replay.unique {c : ClockCompletion} {base stack stop : Val}
    {s t u : Cpu} {left right : List Observation}
    (a : Replay c base stack stop s left t) (b : Replay c base stack stop s right u)
    (atT : t.rip = stop) (atU : u.rip = stop) : t = u ∧ left = right := by
  obtain ⟨tail, eq, remainder⟩ := a.prefix atT b
  cases remainder with
  | done => exact ⟨rfl, by simpa using eq⟩
  | ordinary i insn live inside => exact (inside atU).elim
  | clock live inside => exact (inside atU).elim

def programTrace (c : ClockCompletion) (s : Cpu) : List Observation :=
  match c with
  | .sample sample saved => successTrace sample saved s
  | .error .. => errorTrace c s

def finalState (c : ClockCompletion) (s : Cpu) : Cpu :=
  match c with
  | .sample sample saved => successReturned sample saved s
  | .error .. => returned c s

theorem run {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    Finished c s (finalState c s) (programTrace c s) := by
  cases c with
  | sample sample saved => exact run_success entry sample saved
  | error errno positive bounded writes saved =>
    exact run_error entry _ (errorNonzero errno positive bounded)

theorem trace_bound (c : ClockCompletion) (s : Cpu) : (programTrace c s).length ≤ 17 := by
  cases c <;> simp [programTrace, successTrace, errorTrace]

theorem termination_proof : requirements.termination := by
  intro g c s entry
  have finished := run entry c
  refine ⟨finalState c s, programTrace c s, finished, trace_bound c s, ?_, ?_⟩
  · intro other trace complete
    exact complete.1.unique finished.1 complete.2 finished.2
  · intro mid steps execution
    obtain ⟨tail, positions, _⟩ := finished.1.prefix finished.2 execution
    have bound := trace_bound c s
    rw [positions, List.length_append] at bound
    omega

theorem reference_proof : requirements.reference := by
  intro g c s t events entry complete
  have verified := run entry c
  obtain ⟨same, _⟩ := complete.1.unique verified.1 complete.2 verified.2
  subst t
  cases c with
  | sample sample saved => exact (success_returned entry sample saved).2.1
  | error errno positive bounded writes saved =>
    exact (error_returned entry (.error errno positive bounded writes saved)
      (errorNonzero errno positive bounded)).2.1

end Discv5.ShellNow.X86_64.Linux
