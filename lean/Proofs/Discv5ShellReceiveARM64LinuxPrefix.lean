import Proofs.Discv5ShellReceiveARM64LinuxDeterminism

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

def clockReceipt (c : Completion) (trace : List Discv5.ShellNow.ARM64.Linux.Observation) : List Effect :=
  if trace.any (fun o => o.call.isSome) then [.clock c] else []

inductive Prefix (s : State) : State → List Observation → List Effect → Prop where
  | caller {u events effects}
      (run : Replay s s events effects u) : Prefix s u events effects
  | clock {entry u events before effects} (c : Completion)
      (run : Replay s s events effects entry)
      (address : entry.pc = clockBase s.pc) (link : clockLink s.pc (continuation entry))
      (stack : entry.sp = s.sp - 224)
      (checked : Discv5.ShellNow.ARM64.Linux.Entry entry)
      (inside : Discv5.ShellNow.ARM64.Linux.Prefix entry.pc (continuation entry) c entry before u) :
      Prefix s u (events ++ before.map .clock) (effects ++ clockReceipt c before)
  | endpoint {entry u events before effects}
      (run : Replay s s events effects entry)
      (address : entry.pc = endpointBase s.pc) (link : continuation entry = endpointLink s.pc)
      (stack : entry.sp = s.sp - 224)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .linux entry)
      (source : ReadLoan s entry (entry.readReg64 .x0) 24)
      (target : WriteLoan s entry (entry.readReg64 .x1) 32)
      (inside : Discv5.ShellEndpoint.ARM64.Segment .linux (endpointBase s.pc) (endpointLink s.pc) entry before u) :
      Prefix s u (events ++ before.map .endpoint) effects

private theorem clock_fetch_independent (base : Address) (c d : Completion) (s : State) :
    (Discv5.ShellNow.ARM64.Linux.program base c).fetchMem s.mem s.pc =
    (Discv5.ShellNow.ARM64.Linux.program base d).fetchMem s.mem s.pc := rfl

private theorem clock_before_trap (base : Address) (c d : Completion) (s : State) (ins : Instr)
    (noCall : (Discv5.ShellNow.ARM64.Linux.observe c ins s).call.isSome = false) :
    (Discv5.ShellNow.ARM64.Linux.program base c).evalInst ins s =
      (Discv5.ShellNow.ARM64.Linux.program base d).evalInst ins s ∧
    Discv5.ShellNow.ARM64.Linux.observe c ins s = Discv5.ShellNow.ARM64.Linux.observe d ins s := by
  cases ins <;> try exact ⟨rfl, rfl⟩
  case ldp w signed rt1 rt2 addr => cases w <;> cases signed <;> exact ⟨rfl, rfl⟩
  case system isHvc imm =>
    cases isHvc
    · by_cases zero : imm = 0#16
      · subst imm
        exact Bool.noConfusion noCall
      · constructor
        · simp [Program.evalInst, execInstWithSvc, zero]
        · unfold Discv5.ShellNow.ARM64.Linux.observe
          split <;> simp_all
    · exact ⟨rfl, rfl⟩

private theorem clock_relabel {base stop : Address} {c d : Completion} {s t : State}
    {trace : List Discv5.ShellNow.ARM64.Linux.Observation}
    (path : Discv5.ShellNow.ARM64.Linux.Prefix base stop c s trace t)
    (before : trace.any (·.call.isSome) = false) :
    Discv5.ShellNow.ARM64.Linux.Prefix base stop d s trace t := by
  induction path with
  | empty => exact .empty _
  | @next source last ins tail live inside fetch replay ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at before
    obtain ⟨step, note⟩ := clock_before_trap base c d source ins before.1
    have decoded := (clock_fetch_independent base c d source).symm.trans fetch
    have run := ih before.2
    rw [step] at run
    rw [note]
    exact .next live inside decoded run

theorem clock_prefix {base stop : Address} {c d : Completion} {s t u : State}
    {trace other : List Discv5.ShellNow.ARM64.Linux.Observation}
    (pre : Discv5.ShellNow.ARM64.Linux.Prefix base stop c s trace t)
    (full : Discv5.ShellNow.ARM64.Linux.Returned base stop d s other u)
    (same : trace.any (·.call.isSome) = true → c = d) :
    ∃ rest, other = trace ++ rest := by
  have common : Discv5.ShellNow.ARM64.Linux.Prefix base stop d s trace t := by
    cases observed : trace.any (·.call.isSome)
    · exact clock_relabel pre observed
    · exact same observed ▸ pre
  clear pre same
  induction common generalizing other u with
  | empty => exact ⟨other, rfl⟩
  | next _ inside fetch _ ih =>
    cases full with
    | done returned => exact (inside returned).elim
    | next _ _ fetch' tail =>
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rest, eq⟩ := ih tail
      exact ⟨rest, congrArg (_ :: ·) eq⟩

theorem endpoint_prefix {base stop : Address} {s t u : State}
    {trace other : List Discv5.ShellSockaddr.ARM64.Observation}
    (pre : Discv5.ShellEndpoint.ARM64.Segment .linux base stop s trace t)
    (full : Discv5.ShellEndpoint.ARM64.Completed .linux base stop s other u) :
    ∃ rest, other = trace ++ rest := by
  induction pre generalizing other u with
  | nil => exact ⟨other, rfl⟩
  | next _ inside fetch _ ih =>
    cases full with
    | returned done => exact (inside done).elim
    | next _ _ fetch' tail =>
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rest, eq⟩ := ih tail
      exact ⟨rest, congrArg (_ :: ·) eq⟩

private def replayTrace {owner s t : State} {trace : List Observation}
    {effects : List Effect} (_ : Replay owner s trace effects t) : List Observation := trace

private def replayEffects {owner s t : State} {trace : List Observation}
    {effects : List Effect} (_ : Replay owner s trace effects t) : List Effect := effects

theorem Prefix.extend_trace {s mid final : State} {pre full : List Observation} {used rest actual : List Effect}
    (prefixRun : Prefix s mid pre used) (fullRun : Finished s final full actual)
    (joined : actual.map Effect.receipt = used.map Effect.receipt ++ rest.map Effect.receipt)
    (outsideClock : continuation s ≠ clockBase s.pc)
    (outsideEndpoint : continuation s ≠ endpointBase s.pc) :
    ∃ suffix, full = pre ++ suffix := by
  cases prefixRun with
  | caller run =>
    obtain ⟨suffix, _, eq, _, _, _⟩ := run.extend fullRun.1 joined fullRun.2
    exact ⟨suffix, eq⟩
  | endpoint run address link stack checked source target path =>
    obtain ⟨after, tailEffects, eq, _, _, tail⟩ := run.extend fullRun.1 joined fullRun.2
    cases tail with
    | done => exact (outsideEndpoint (fullRun.2.symm.trans address)).elim
    | ordinary _ _ fetched => exact (slot_not_endpoint (fetched.2.1.symm.trans address)).elim
    | clock _ atPC => exact (clock_not_endpoint (atPC.symm.trans address)).elim
    | poll _ fetched => exact (slot_not_endpoint (fetched.2.1.symm.trans address)).elim
    | receive _ fetched => exact (slot_not_endpoint (fetched.2.1.symm.trans address)).elim
    | endpoint _ _ _ _ _ _ _ child later =>
      obtain ⟨suffix, childEq⟩ := endpoint_prefix path child
      refine ⟨suffix.map .endpoint ++ replayTrace later, ?_⟩
      rw [eq, childEq, List.map_append]
      simp only [replayTrace, List.append_assoc]
  | @clock entry u events before effects c run address link stack checked path =>
    rw [List.map_append, List.append_assoc, ← List.map_append] at joined
    obtain ⟨after, tailEffects, eq, _, restEq, tail⟩ := run.extend fullRun.1 joined fullRun.2
    cases tail with
    | done => exact (outsideClock (fullRun.2.symm.trans address)).elim
    | ordinary _ _ fetched => exact (slot_not_clock (fetched.2.1.symm.trans address)).elim
    | endpoint atPC => exact (clock_not_endpoint (address.symm.trans atPC)).elim
    | poll _ fetched => exact (slot_not_clock (fetched.2.1.symm.trans address)).elim
    | receive _ fetched => exact (slot_not_clock (fetched.2.1.symm.trans address)).elim
    | clock eventual _ _ _ _ _ child later =>
      have matching : before.any (·.call.isSome) = true → c = eventual := by
        intro yes
        have same : (.clock eventual :: replayEffects later).map Effect.receipt =
            (clockReceipt c before ++ rest).map Effect.receipt := restEq
        simp only [clockReceipt, yes, if_true, List.cons_append, List.nil_append,
          List.map_cons, Effect.receipt, List.cons.injEq] at same
        exact (Receipt.clock.inj same.1).symm
      obtain ⟨suffix, childEq⟩ := clock_prefix path child matching
      refine ⟨suffix.map .clock ++ replayTrace later, ?_⟩
      rw [eq, childEq, List.map_append]
      simp only [replayTrace, List.append_assoc]

end Discv5.ShellReceive.ARM64.Linux
