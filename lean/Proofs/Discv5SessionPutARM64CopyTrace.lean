import Proofs.Discv5SessionPutARM64CallLengths
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem linked_copy_public_eq (a b : State) (offset : Address)
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (x0 : a.readReg64 .x0 = b.readReg64 .x0)
    (x1 : a.readReg64 .x1 = b.readReg64 .x1)
    (x2 : a.readReg64 .x2 = b.readReg64 .x2) :
    Discv5.Copy.ARM64.PublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+offset))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+offset)) := by
  constructor
  · simp [State.setPC,pc]
  · simpa [Discv5.Copy.ARM64.destination,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using x0
  · simpa [Discv5.Copy.ARM64.source,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using x1
  · simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat x2
  · simpa [State.setPC,State.writeReg64] using sp
  · simp [Discv5.Copy.ARM64.continuation,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pc]

def copyAccess (e : Discv5.Copy.ARM64.Observation) : Access := ⟨e.pc,e.read,e.write⟩

theorem copy_observation_access (s : State) (i : Instr) (allowed : i ∈ Discv5.Copy.ARM64.instructions) :
    observe s i = copyAccess (Discv5.Copy.ARM64.observe s i) := by
  simp only [Discv5.Copy.ARM64.instructions,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
    simp [observe,copyAccess,Discv5.Copy.ARM64.observe,Discv5.SessionFind.ARM64.observe,
      Discv5.Copy.ARM64.compare,Discv5.Copy.ARM64.branchToBytes,Discv5.Copy.ARM64.loadWord,
      Discv5.Copy.ARM64.storeWord,Discv5.Copy.ARM64.subEight,Discv5.Copy.ARM64.wordBack,
      Discv5.Copy.ARM64.branchToRet,Discv5.Copy.ARM64.loadByte,Discv5.Copy.ARM64.storeByte,
      Discv5.Copy.ARM64.subOne,Discv5.Copy.ARM64.byteBack,Discv5.Copy.ARM64.ret,
      evalAddrMode,Discv5.Bucket.ARM64.observe,State.readReg64]

theorem lift_copy_trace {base stop cb cs : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop)
    (allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions) :
    Replay base stop s (trace.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.Copy.ARM64.observe s i) (by simp)
      simpa only [copy_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he; exact outside e (by simp [he])
    have tailAllowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro e he; exact allowed e (by simp [he])
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have inst := allowed (Discv5.Copy.ARM64.observe s i) (by simp)
    have instEq : (Discv5.Copy.ARM64.observe s i).instruction = i := by
      unfold Discv5.Copy.ARM64.observe
      repeat split <;> rfl
    rw [instEq] at inst
    have eval : (program base).evalInst i s = (Discv5.Copy.ARM64.program cb).evalInst i s := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inst
      rcases inst with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    have obs := copy_observation_access s i inst
    simpa only [List.map_cons,← obs,eval] using Replay.next running ne fetch (by simpa only [← eval] using ih tail tailAllowed)

theorem first_copy_public_trace {base stop : Address} {a b : State}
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
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb := by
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
  refine ⟨_,ta,tb,Replay.append ba liftA,?_⟩
  rw [obs,equalTrace]
  exact Replay.append bb liftB

theorem second_copy_public_trace {base stop : Address} {a b : State}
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
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb := by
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
  refine ⟨_,ta,tb,Replay.append ba liftA,?_⟩
  rw [obs,equalTrace]
  exact Replay.append bb liftB

theorem first_copy_public_trace_state {base stop : Address} {a b : State}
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
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (39 : Site) ∧ tb.pc = sitePC base (39 : Site) ∧
      ta.status = .Running ∧ tb.status = .Running ∧
      Discv5.Copy.ARM64.kept ta = Discv5.Copy.ARM64.kept ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7112#64))) ∧
      Discv5.Copy.ARM64.kept tb = Discv5.Copy.ARM64.kept ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7112#64))) := by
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
  refine ⟨_,ta,tb,Replay.append ba liftA,?_,retA,retB,da.2.2,db.2.2,
    (ARM64.discv5_copy.equal.abi _ _ _ ea da).2,(ARM64.discv5_copy.equal.abi _ _ _ eb db).2⟩
  rw [obs,equalTrace]
  exact Replay.append bb liftB

theorem second_copy_public_trace_state {base stop : Address} {a b : State}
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
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = sitePC base (43 : Site) ∧ tb.pc = sitePC base (43 : Site) ∧
      ta.status = .Running ∧ tb.status = .Running ∧
      Discv5.Copy.ARM64.kept ta = Discv5.Copy.ARM64.kept ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-7128#64))) ∧
      Discv5.Copy.ARM64.kept tb = Discv5.Copy.ARM64.kept ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-7128#64))) := by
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
  refine ⟨_,ta,tb,Replay.append ba liftA,?_,retA,retB,da.2.2,db.2.2,
    (ARM64.discv5_copy.equal.abi _ _ _ ea da).2,(ARM64.discv5_copy.equal.abi _ _ _ eb db).2⟩
  rw [obs,equalTrace]
  exact Replay.append bb liftB
end Discv5.SessionPut.ARM64
