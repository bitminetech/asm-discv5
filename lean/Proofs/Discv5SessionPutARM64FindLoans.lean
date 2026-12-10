import Proofs.Discv5SessionPutARM64FindClassified
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem checked_find_replay_loans {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (outside : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))))
    (calleeStop : ¬Discv5.SessionFind.ARM64.CodeRegion ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))) stop) :
    ∃ t trace, Replay base stop s ([observe s (.bl (-236))] ++ trace) t ∧
      (∀ e ∈ trace, Discv5.SessionFind.ARM64.Granted ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))) e) ∧
      (observe s (.bl (-236))).read = none ∧ (observe s (.bl (-236))).write = none := by
  obtain ⟨t,trace,branch,done,_⟩ := find_call_equal loaded running pc outside entry
  have classified := Discv5.SessionFind.ARM64.classified_completed entry done
  have tail := lift_find_classified (base := base) classified (find_trace_outside entry done calleeStop)
  have grants := (ARM64.discv5_session_find.equal.memorySafety _ _ _ entry done).1
  exact ⟨t,trace,branch.append tail,grants,rfl,rfl⟩

theorem paired_find_replay_loans {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop) :
    ∃ ta tb xa xb,
      Discv5.SessionFind.ARM64.Completed ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) ta xa ∧
      Discv5.SessionFind.ARM64.Completed ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) tb xb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ xa = xb ∧
      Replay base stop a ([observe a (.bl (-236))] ++ xa) ta ∧
      Replay base stop b ([observe a (.bl (-236))] ++ xa) tb ∧
      (∀ e ∈ xa, Discv5.SessionFind.ARM64.Granted ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) e) ∧
      (∀ e ∈ xb, Discv5.SessionFind.ARM64.Granted ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) e) := by
  obtain ⟨ta,xa,ba,da,_⟩ := find_call_equal la ra pa (pa ▸ outside) ea
  obtain ⟨tb,xb,bb,db,_⟩ := find_call_equal lb rb pb (pb ▸ outside) eb
  obtain ⟨eqTrace,eqResult⟩ := find_checked_public2 ea eb same da db
  have liftA := lift_find_classified (base := base) (Discv5.SessionFind.ARM64.classified_completed ea da) (find_trace_outside ea da stopA)
  have liftB := lift_find_classified (base := base) (Discv5.SessionFind.ARM64.classified_completed eb db) (find_trace_outside eb db stopB)
  have obs : observe a (.bl (-236)) = observe b (.bl (-236)) := by
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pa,pb]
  refine ⟨ta,tb,xa,xb,da,db,eqResult,eqTrace,ba.append liftA,?_,(ARM64.discv5_session_find.equal.memorySafety _ _ _ ea da).1,(ARM64.discv5_session_find.equal.memorySafety _ _ _ eb db).1⟩
  rw [obs,eqTrace]
  exact bb.append liftB

end Discv5.SessionPut.ARM64
