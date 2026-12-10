import Proofs.Discv5SessionPutARM64CopyTraceFrame
import Proofs.Discv5SessionPutARM64CopyLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem first_copy_public_trace_state_loans {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (38 : Site)) (pb : b.pc = sitePC base (38 : Site))
    (outside : sitePC base (38 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))).pc 48 stop) :
    ∃ trace ta tb, ∃ ca cb : List Discv5.Copy.ARM64.Observation, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      trace = [observe a (.bl (-7112))] ++ ca.map copyAccess ∧ trace = [observe b (.bl (-7112))] ++ cb.map copyAccess ∧
      (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) e) ∧
      (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))) e) ∧
      Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.Completed ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) ta ca ∧
      ta.pc = sitePC base (39 : Site) ∧ tb.pc = sitePC base (39 : Site) ∧
      ta.status = .Running ∧ tb.status = .Running ∧
      Discv5.Copy.ARM64.kept ta = Discv5.Copy.ARM64.kept ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.kept tb = Discv5.Copy.ARM64.kept ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))) ∧
      (∀ x, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))) (Discv5.Copy.ARM64.size ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64)))) x → ta.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64)))) (Discv5.Copy.ARM64.size ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64)))) x → tb.mem.cells x = b.mem.cells x) ∧
      (∀ x, ta.mem.perm x = a.mem.perm x) ∧ (∀ x, tb.mem.perm x = b.mem.perm x) := by
  obtain ⟨ta,xa,ba,da,_⟩ := first_copy_equal la ra pa (pa ▸ outside) ea
  obtain ⟨tb,xb,bb,db,_⟩ := first_copy_equal lb rb pb (pb ▸ outside) eb
  have equalTrace := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ ea eb same da db).1
  have aa : ∀ e ∈ xa, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e he; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).1 e he).1
  have ab : ∀ e ∈ xb, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e he; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).1 e he).1
  have liftA := lift_copy_trace (base := base) da.1 (copy_trace_outside ea da calleeStopA) aa
  have liftB := lift_copy_trace (base := base) db.1 (copy_trace_outside eb db calleeStopB) ab
  have obs : observe a (.bl (-7112)) = observe b (.bl (-7112)) := by
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pa,pb]
  have retA : ta.pc = sitePC base (39 : Site) := by
    rw [da.2.1]
    simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC]
    bv_omega
  have retB : tb.pc = sitePC base (39 : Site) := by
    rw [db.2.1]
    simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC]
    bv_omega
  refine ⟨_,ta,tb,xa,xb,Replay.append ba liftA,?_,rfl,?_,checked_copy_mapped_loans ea da,checked_copy_mapped_loans eb db,ea,da,retA,retB,da.2.2,db.2.2,
    (ARM64.discv5_copy.equal.abi _ _ _ ea da).2,(ARM64.discv5_copy.equal.abi _ _ _ eb db).2,?_,?_,?_,?_⟩
  · rw [obs,equalTrace]
    exact Replay.append bb liftB
  · rw [obs,equalTrace]
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).2.1
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).2.1
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).2.2
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).2.2

theorem second_copy_public_trace_state_loans {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (42 : Site)) (pb : b.pc = sitePC base (42 : Site))
    (outside : sitePC base (42 : Site) ≠ stop)
    (ea : Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))))
    (eb : Discv5.Copy.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (same : Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))))
    (calleeStopA : ¬Discv5.Copy.ARM64.Within ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))).pc 48 stop)
    (calleeStopB : ¬Discv5.Copy.ARM64.Within ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))).pc 48 stop) :
    ∃ trace ta tb, ∃ ca cb : List Discv5.Copy.ARM64.Observation, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      trace = [observe a (.bl (-7128))] ++ ca.map copyAccess ∧ trace = [observe b (.bl (-7128))] ++ cb.map copyAccess ∧
      (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))) e) ∧
      (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))) e) ∧
      Discv5.Copy.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))) ∧
      Discv5.Copy.ARM64.Completed ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))) ta ca ∧
      ta.pc = sitePC base (43 : Site) ∧ tb.pc = sitePC base (43 : Site) ∧
      ta.status = .Running ∧ tb.status = .Running ∧
      Discv5.Copy.ARM64.kept ta = Discv5.Copy.ARM64.kept ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))) ∧
      Discv5.Copy.ARM64.kept tb = Discv5.Copy.ARM64.kept ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))) ∧
      (∀ x, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64)))) (Discv5.Copy.ARM64.size ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64)))) x → ta.mem.cells x = a.mem.cells x) ∧
      (∀ x, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64)))) (Discv5.Copy.ARM64.size ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64)))) x → tb.mem.cells x = b.mem.cells x) ∧
      (∀ x, ta.mem.perm x = a.mem.perm x) ∧ (∀ x, tb.mem.perm x = b.mem.perm x) := by
  obtain ⟨ta,xa,ba,da,_⟩ := second_copy_equal la ra pa (pa ▸ outside) ea
  obtain ⟨tb,xb,bb,db,_⟩ := second_copy_equal lb rb pb (pb ▸ outside) eb
  have equalTrace := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ ea eb same da db).1
  have aa : ∀ e ∈ xa, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e he; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).1 e he).1
  have ab : ∀ e ∈ xb, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e he; exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).1 e he).1
  have liftA := lift_copy_trace (base := base) da.1 (copy_trace_outside ea da calleeStopA) aa
  have liftB := lift_copy_trace (base := base) db.1 (copy_trace_outside eb db calleeStopB) ab
  have obs : observe a (.bl (-7128)) = observe b (.bl (-7128)) := by
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pa,pb]
  have retA : ta.pc = sitePC base (43 : Site) := by
    rw [da.2.1]
    simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC]
    bv_omega
  have retB : tb.pc = sitePC base (43 : Site) := by
    rw [db.2.1]
    simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC]
    bv_omega
  refine ⟨_,ta,tb,xa,xb,Replay.append ba liftA,?_,rfl,?_,checked_copy_mapped_loans ea da,checked_copy_mapped_loans eb db,ea,da,retA,retB,da.2.2,db.2.2,
    (ARM64.discv5_copy.equal.abi _ _ _ ea da).2,(ARM64.discv5_copy.equal.abi _ _ _ eb db).2,?_,?_,?_,?_⟩
  · rw [obs,equalTrace]
    exact Replay.append bb liftB
  · rw [obs,equalTrace]
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).2.1
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).2.1
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ ea da).2.2
  · simpa [State.setPC,State.writeReg64] using (ARM64.discv5_copy.equal.memorySafety _ _ _ eb db).2.2

end Discv5.SessionPut.ARM64
