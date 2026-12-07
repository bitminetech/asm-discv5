import Proofs.Discv5ShellNowARM64LinuxRun

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span slice)

set_option maxHeartbeats 2500000

theorem terminal_frame (c : Completion) (s : State) : Frame (buffer s) s.mem (terminal c s).mem := by
  cases reply : c.reply <;> rw [terminal, reply] <;> exact memory_frame c _ _

set_option linter.unusedSimpArgs false in
private theorem read_other (s : State) (w r : BitVec 5) (v : Address) (different : r ≠ w) :
    (s.writeReg64 (.gpr w) v).regs.read r = s.regs.read r := by
  by_cases ignored : (w == 31#5) = true <;>
    simp only [State.writeReg64, ignored, Bool.false_eq_true, if_true, if_false, RegFile.read, RegFile.write, different]

private theorem read_setPC (s : State) (pc : Address) (r : BitVec 5) :
    (s.setPC pc).regs.read r = s.regs.read r := rfl

private theorem read_advance (s : State) (r : BitVec 5) :
    s.advancePC.regs.read r = s.regs.read r := rfl

private theorem read_setMem (s : State) (m : Memory) (r : BitVec 5) :
    (s.setMem m).regs.read r = s.regs.read r := rfl

private theorem read_sp (s : State) (sp : Address) (r : BitVec 5) :
    (s.writeReg64 .sp sp).regs.read r = s.regs.read r := rfl

set_option linter.unusedSimpArgs false in
theorem terminal_abi (c : Completion) {s : State} (entry : Entry s) : ABI s (terminal c s) := by
  cases reply : c.reply
  all_goals
    rw [terminal, reply]
    refine ⟨rfl, entry.running, rfl, ?_⟩
    intro r h0 h1 h8 h9 h10 h11
    change r ≠ 0#5 at h0
    change r ≠ 1#5 at h1
    simp only [returned, restored, calculated, truncatedNS, divisorReady, divisorLow,
      scaledSeconds, scaleFactor, writeNext, sampleLoaded, chosen, zeroedResult, savedStatus, clocked,
      ready, clockAddress, clockId, pushed, Reg.x0, Reg.x1]
    repeat' first
      | rw [read_setPC]
      | rw [read_advance]
      | rw [read_setMem]
      | rw [read_sp]
      | rw [read_other _ _ _ _ h0]
      | rw [read_other _ _ _ _ h1]
      | rw [read_other _ _ _ _ h8]
      | rw [read_other _ _ _ _ h9]
      | rw [read_other _ _ _ _ h10]
      | rw [read_other _ _ _ _ h11]

theorem terminal_effects (c : Completion) (s : State) : Effects s (terminal c s) := by
  cases reply : c.reply <;> rw [terminal, reply] <;> rfl

private theorem instruction_grant {s : State} (entry : Entry s) (site : Nat) (bound : site < 17) :
    Span s.pc 68 (sitePC s.pc site) 4 ∧ s.mem.canExec (sitePC s.pc site) 4 = true :=
  ⟨slice (off := 4 * site) (by omega), (entry.imageLoaded ⟨site, bound⟩).2.1⟩

private theorem quiet_grant {s : State} (entry : Entry s) (site : Nat) (bound : site < 17) :
    Granted s (quiet s site) := by
  obtain ⟨span, exec⟩ := instruction_grant entry site bound
  refine ⟨span, exec, ?_, ?_⟩
  · intro _ _ impossible
    contradiction
  · intro _ impossible
    contradiction

private theorem sample_grant {s : State} (entry : Entry s) : Granted s (loadSample s) := by
  obtain ⟨span, exec⟩ := instruction_grant entry 8 (by decide)
  refine ⟨span, exec, ?_, ?_⟩
  · intro a n same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
    refine ⟨fun i bound => ?_, entry.stackRead⟩
    exact ⟨i, bound, rfl⟩
  · intro _ impossible
    contradiction

private theorem trap_grant {s : State} (entry : Entry s) (c : Completion) :
    Granted s (trap s c) := by
  obtain ⟨span, exec⟩ := instruction_grant entry 4 (by decide)
  refine ⟨span, exec, ?_, ?_⟩
  · intro _ _ impossible
    contradiction
  · intro event same
    obtain rfl := (Option.some.inj same : kernelEvent s c = event)
    refine ⟨rfl, rfl, rfl, entry.stackWrite, ?_⟩
    intro a member
    obtain ⟨⟨i, value⟩, _, rfl⟩ := List.mem_map.mp member
    exact ⟨i.val, i.isLt, rfl⟩

set_option linter.unusedSimpArgs false in
theorem trace_grant {s : State} (entry : Entry s) (c : Completion) (e : Observation)
    (member : e ∈ trace c s) : Granted s e := by
  cases reply : c.reply <;>
    simp only [trace, reply, successTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' first | rcases member with member | member
  all_goals
    try subst e
    first
    | apply quiet_grant entry <;> decide
    | exact sample_grant entry
    | exact trap_grant entry c

theorem trace_bound (c : Completion) (s : State) : (trace c s).length ≤ 17 := by
  cases reply : c.reply <;> rw [trace, reply]
  · exact (show 17 ≤ 17 by decide)
  · exact (show 10 ≤ 17 by decide)

theorem trace_public {c d : Completion} {s u : State} (same : SamePublic c d s u) :
    trace c s = trace d u := by
  obtain ⟨pc, sp, _, rfl⟩ := same
  cases reply : c.reply <;>
    simp only [trace, reply, trap, quiet, successTrace, loadSample, kernelEvent, buffer, sitePC, pc, sp]

theorem trace_effect (c : Completion) (s : State) :
    (trace c s).filterMap Observation.call = [kernelEvent s c] := by
  cases reply : c.reply <;> simp [trace, reply, trap, quiet, successTrace, loadSample]

private theorem complete {c : Completion} {s t : State} {events : List Observation} (entry : Entry s)
    (done : Returned s.pc (continuation s) c s events t) : t = terminal c s ∧ events = trace c s :=
  done.unique (execute c entry)

theorem prove : Equal requirements where
  reference := by
    intro c s t events entry done
    rw [(complete entry done).1]
    exact result c s
  abi := by
    intro c s t events entry done
    rw [(complete entry done).1]
    exact terminal_abi c entry
  memorySafety := by
    intro c s t events entry done
    obtain ⟨rfl,rfl⟩ := complete entry done
    exact ⟨trace_grant entry c, (terminal_frame c s).1⟩
  termination := by
    intro c s entry
    have done := execute c entry
    exact ⟨terminal c s, trace c s, done, trace_bound c s, fun _ _ other => other.unique done⟩
  concurrency := by
    intro c s u t events entry peer same done
    obtain ⟨rfl,rfl⟩ := complete entry done
    rw [trace_public same]
    exact ⟨terminal c u, execute c peer, (result c u).trans (result c s).symm, (terminal_frame c u).1⟩
  publicTrace := by
    intro c d s u t v events other entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same]
  disclosure := by
    intro c d s u t v events other entry peer same done ran
    obtain ⟨_,_,_,rfl⟩ := same
    obtain ⟨rfl,_⟩ := complete entry done
    obtain ⟨rfl,_⟩ := complete peer ran
    exact (result c s).trans (result c u).symm
  timing := by
    intro cost mul div c d s u t v events other entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same, same.2.2.2]
  effects := by
    intro c s t events entry done
    obtain ⟨rfl,rfl⟩ := complete entry done
    exact ⟨terminal_effects c s, trace_effect c s⟩

end Discv5.ShellNow.ARM64.Linux
