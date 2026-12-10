import Proofs.Discv5SessionPutARM64CopyTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def CopyLoanGranted (s : State) (event : Access) : Prop :=
  (∀ i < 4, Discv5.Copy.ARM64.Within s.pc 48 (event.pc+BitVec.ofNat 64 i) ∧
    s.mem.canExec (event.pc+BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, event.read = some (a,w) → ∀ i < w,
    Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s) (a+BitVec.ofNat 64 i) ∧
    s.mem.canRead (a+BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, event.write = some (a,w) → ∀ i < w,
    Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) (a+BitVec.ofNat 64 i) ∧
    s.mem.canWrite (a+BitVec.ofNat 64 i) 1 = true)

theorem checked_copy_mapped_loans {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t trace) :
    ∀ e ∈ trace.map copyAccess, CopyLoanGranted s e := by
  intro e he
  obtain ⟨child,hchild,rfl⟩ := List.mem_map.mp he
  have grant := (ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 child hchild
  exact ⟨grant.2.1,grant.2.2.1,grant.2.2.2⟩

theorem first_copy_replay_loans {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))))
    (calleeStop : ¬Discv5.Copy.ARM64.Within ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))).pc 48 stop) :
    ∃ (t : State) (trace : List Discv5.Copy.ARM64.Observation), Replay base stop s ([observe s (.bl (-7112))] ++ trace.map copyAccess) t ∧
      (∀ e ∈ trace.map copyAccess, CopyLoanGranted ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))) e) ∧
      (observe s (.bl (-7112))).read = none ∧ (observe s (.bl (-7112))).write = none := by
  obtain ⟨t,trace,branch,done,_,_⟩ := first_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e h; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e h).1
  have tail := lift_copy_trace (base := base) done.1 (copy_trace_outside entry done calleeStop) allowed
  exact ⟨t,trace,branch.append tail,checked_copy_mapped_loans entry done,rfl,rfl⟩

theorem second_copy_replay_loans {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.Copy.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))))
    (calleeStop : ¬Discv5.Copy.ARM64.Within ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))).pc 48 stop) :
    ∃ (t : State) (trace : List Discv5.Copy.ARM64.Observation), Replay base stop s ([observe s (.bl (-7128))] ++ trace.map copyAccess) t ∧
      (∀ e ∈ trace.map copyAccess, CopyLoanGranted ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))) e) ∧
      (observe s (.bl (-7128))).read = none ∧ (observe s (.bl (-7128))).write = none := by
  obtain ⟨t,trace,branch,done,_,_⟩ := second_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e h; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e h).1
  have tail := lift_copy_trace (base := base) done.1 (copy_trace_outside entry done calleeStop) allowed
  exact ⟨t,trace,branch.append tail,checked_copy_mapped_loans entry done,rfl,rfl⟩

end Discv5.SessionPut.ARM64
