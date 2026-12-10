import Proofs.Discv5SessionPutARM64CallLengths
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem first_copy_replay_equal_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (38 : Site)) (outside : s.pc ≠ stop) (size32 : s.readReg64 .x2 = 32#64)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))).pc 48 stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7112#64))
    ∃ t events, Replay base stop s events t ∧ events.length = 29 ∧
      t.pc = Discv5.Copy.ARM64.continuation linked ∧ t.status = .Running ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a →
        t.mem.cells a = linked.mem.cells a) ∧
      ∀ a, t.mem.perm a = linked.mem.perm a := by
  dsimp only
  obtain ⟨t,trace,branch,done,dest,bytes⟩ := first_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e mem
    exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e mem).1
  obtain ⟨events, run, eventsLen⟩ := lift_copy_length done.1 (copy_trace_outside entry done calleeStop) allowed
  have abi := ARM64.discv5_copy.equal.abi _ _ _ entry done
  have safety := ARM64.discv5_copy.equal.memorySafety _ _ _ entry done
  obtain ⟨q,canonical,canonicalDone,steps,canonicalLen,_,unique,_⟩ := ARM64.discv5_copy.equal.termination _ entry
  have same := (unique t trace done).2
  have sizeVal : Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7112#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat size32
  rw [sizeVal] at canonicalLen
  have traceLen : trace.length = 28 := by
    rw [same]
    simpa using canonicalLen
  exact ⟨t,_,Replay.append branch run,by simp [eventsLen,traceLen],done.2.1,done.2.2,dest,bytes,abi.2,safety.2.1,safety.2.2⟩

theorem second_copy_replay_equal_length {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (42 : Site)) (outside : s.pc ≠ stop) (size32 : s.readReg64 .x2 = 32#64)
    (entry : Discv5.Copy.ARM64.Entry
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))))
    (calleeStop : ¬ Discv5.Copy.ARM64.Within
      ((s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))).pc 48 stop) :
    let linked := (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-7128#64))
    ∃ t events, Replay base stop s events t ∧ events.length = 29 ∧
      t.pc = Discv5.Copy.ARM64.continuation linked ∧ t.status = .Running ∧
      Discv5.Copy.ARM64.destination t = Discv5.Copy.ARM64.destination linked + BitVec.ofNat 64 (Discv5.Copy.ARM64.size linked) ∧
      Discv5.Copy.ARM64.readBytes t.mem (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes linked.mem (Discv5.Copy.ARM64.source linked) (Discv5.Copy.ARM64.size linked)) ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept linked ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination linked) (Discv5.Copy.ARM64.size linked) a →
        t.mem.cells a = linked.mem.cells a) ∧
      ∀ a, t.mem.perm a = linked.mem.perm a := by
  dsimp only
  obtain ⟨t,trace,branch,done,dest,bytes⟩ := second_copy_equal loaded running pc outside entry
  have allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
    intro e mem
    exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e mem).1
  obtain ⟨events, run, eventsLen⟩ := lift_copy_length done.1 (copy_trace_outside entry done calleeStop) allowed
  have abi := ARM64.discv5_copy.equal.abi _ _ _ entry done
  have safety := ARM64.discv5_copy.equal.memorySafety _ _ _ entry done
  obtain ⟨q,canonical,canonicalDone,steps,canonicalLen,_,unique,_⟩ := ARM64.discv5_copy.equal.termination _ entry
  have same := (unique t trace done).2
  have sizeVal : Discv5.Copy.ARM64.size ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-7128#64))) = 32 := by
    simpa [Discv5.Copy.ARM64.size,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using congrArg BitVec.toNat size32
  rw [sizeVal] at canonicalLen
  have traceLen : trace.length = 28 := by
    rw [same]
    simpa using canonicalLen
  exact ⟨t,_,Replay.append branch run,by simp [eventsLen,traceLen],done.2.1,done.2.2,dest,bytes,abi.2,safety.2.1,safety.2.2⟩


end Discv5.SessionPut.ARM64
