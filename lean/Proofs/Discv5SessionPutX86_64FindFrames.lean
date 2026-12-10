import Proofs.Discv5SessionPutX86_64FindObserve
import Equal.Discv5SessionFindX86_64
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem find_no_write_mem (s : Cpu) (i : Instr) (live : s.ms = none)
    (member : i ∈ Discv5.SessionFind.X86_64.instructions)
    (noWrite : (Discv5.SessionFind.X86_64.observe s i).write = none) :
    (step i s).mem = s.mem := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [Discv5.SessionFind.X86_64.observe, step, Cpu.stopped, Op.lockIllegal,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Cpu.push, Cpu.popValue, wellFormed2, Operand.isMem, Discv5.SessionFind.X86_64.relative]
  all_goals (split <;> try split <;> rfl)
  all_goals rfl

theorem equal_no_write_mem (s : Cpu) (i : Instr) (live : s.ms = none)
    (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions)
    (noWrite : (Discv5.SessionFind.X86_64.observe s i).write = none) :
    (step i s).mem = s.mem := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [Discv5.SessionFind.X86_64.observe, step, Cpu.stopped, Op.lockIllegal,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Cpu.push, Cpu.popValue, wellFormed2, Operand.isMem]
  all_goals (split <;> try split <;> rfl)
  all_goals rfl


theorem find_write_mem (s : Cpu) (i : Instr) (live : s.ms = none)
    (member : i ∈ Discv5.SessionFind.X86_64.instructions) {p q : Address} {n : Nat}
    (write : (Discv5.SessionFind.X86_64.observe s i).write = some (p, n))
    (outside : ∀ j < n, q ≠ p + BitVec.ofNat 64 j) :
    (step i s).mem.read q = s.mem.read q := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [Discv5.SessionFind.X86_64.observe, step, Cpu.stopped, Op.lockIllegal,
    Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Cpu.push, Cpu.popValue,
    wellFormed2, Operand.isMem, Discv5.SessionFind.X86_64.relative, Mem.writeSize,
    Discv5.Bucket.X86_64.writeN_outside]
  all_goals rcases write with ⟨rfl, rfl⟩
  all_goals (try split <;> simp_all [Regs.get, Discv5.Bucket.X86_64.writeN_outside])
  all_goals apply Discv5.Bucket.X86_64.writeN_outside
  all_goals simpa [Regs.get] using outside


theorem find_local_member {base : Address} {s : Cpu} {i : Instr}
    (loaded : Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem)
    (inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i) :
    i ∈ Discv5.SessionFind.X86_64.instructions := by
  unfold Discv5.SessionFind.X86_64.fetch at fetched
  dsimp only at fetched
  rw [if_pos inside] at fetched
  split at fetched
  next member =>
    rw [loaded] at fetched
    exact find_decode_member member fetched
  next => contradiction

theorem equal_member {base : Address} {s : Cpu} {i : Instr}
    (loaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem)
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i) :
    i ∈ Discv5.Model.ByteEqual.X86_64.instructions := by
  obtain ⟨site, here⟩ := equal_fetch_site fetched
  have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction loaded site here
  have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (fetched.symm.trans actual)
  subst i
  rw [getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
  exact List.getElem_mem site.isLt

theorem equal_never_writes (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) :
    (Discv5.SessionFind.X86_64.observe s i).write = none := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem find_step_frame {base : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial s : Cpu} {i : Instr} (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (frame : Discv5.SessionFind.X86_64.Frame initial s.mem) (live : s.ms = none)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i)
    (grant : ∀ p n, (Discv5.SessionFind.X86_64.observe s i).write = some (p, n) →
      ∀ j < n, (Discv5.SessionFind.X86_64.stack initial).Contains (p + BitVec.ofNat 64 j)) :
    Discv5.SessionFind.X86_64.Frame initial (step i s).mem := by
  have caller := Discv5.SessionFind.X86_64.Frame.caller entry frame
  have leaf := Discv5.SessionFind.X86_64.Frame.callee entry frame
  rw [baseEq] at caller leaf
  change Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem at leaf
  intro q outside
  by_cases inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length
  · have member := find_local_member caller inside fetched
    cases h : (Discv5.SessionFind.X86_64.observe s i).write with
    | none => rw [find_no_write_mem s i live member h]; exact frame q outside
    | some pair =>
      obtain ⟨p, n⟩ := pair
      have apart : ∀ j < n, q ≠ p + BitVec.ofNat 64 j := by
        intro j hj eq
        exact outside (eq ▸ grant p n h j hj)
      exact (find_write_mem s i live member h apart).trans (frame q outside)
  · have child : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i := by
      unfold Discv5.SessionFind.X86_64.fetch at fetched
      dsimp only at fetched
      rw [if_neg inside] at fetched
      exact fetched
    have member := equal_member leaf child
    rw [equal_no_write_mem s i live member (equal_never_writes s i member)]
    exact frame q outside


theorem find_replay_frame {base stop : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial s t : Cpu} {events : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (run : Discv5.SessionFind.X86_64.Replay (findTarget base) stop s events t)
    (frame : Discv5.SessionFind.X86_64.Frame initial s.mem)
    (grants : ∀ e ∈ events, Discv5.SessionFind.X86_64.Granted authority initial e) :
    Discv5.SessionFind.X86_64.Frame initial t.mem := by
  induction run with
  | done => exact frame
  | @next u v i tail live away fetched rest ih =>
    have granted := grants _ (List.mem_cons_self ..)
    have nextFrame := find_step_frame entry baseEq frame live fetched (fun p n h j hj => (granted.2.2 p n h j hj).1)
    apply ih nextFrame
    intro e member
    exact grants e (List.mem_cons_of_mem _ member)

theorem find_checked_prefix_frame {base : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial final mid : Cpu} {trace earlier : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (complete : Discv5.SessionFind.X86_64.Completed initial final trace)
    (run : Discv5.SessionFind.X86_64.Replay (findTarget base)
      (Discv5.SessionFind.X86_64.continuation initial) initial earlier mid) :
    Discv5.SessionFind.X86_64.Frame initial mid.mem := by
  have full : Discv5.SessionFind.X86_64.Replay (findTarget base)
      (Discv5.SessionFind.X86_64.continuation initial) initial trace final := by
    simpa only [baseEq] using complete.1
  obtain ⟨tail, traceEq, _⟩ := full.prefix complete.2 run
  have allGranted := (X86_64.discv5_session_find.equal.memorySafety authority initial final trace entry complete).1
  apply find_replay_frame entry baseEq run (fun _ _ => rfl)
  intro e member
  apply allGranted e
  rw [traceEq]
  exact List.mem_append_left _ member

theorem find_checked_replay_lift {base : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial final : Cpu} {trace : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (complete : Discv5.SessionFind.X86_64.Completed initial final trace) :
    Replay base (Discv5.SessionFind.X86_64.continuation initial) initial trace final := by
  apply find_replay_lift (by simpa only [baseEq] using complete.1)
  intro mid earlier run
  have frame := find_checked_prefix_frame entry baseEq complete run
  have caller := Discv5.SessionFind.X86_64.Frame.caller entry frame
  have leaf := Discv5.SessionFind.X86_64.Frame.callee entry frame
  rw [baseEq] at caller leaf
  exact ⟨caller, leaf⟩


theorem find_checked_call {base : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial : Cpu} (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base) :
    ∃ final trace,
      Replay base (Discv5.SessionFind.X86_64.continuation initial) initial trace final ∧
      Discv5.SessionFind.X86_64.Completed initial final trace ∧
      final.regs.rax = Discv5.SessionFind.X86_64.resultAddress initial ∧
      Discv5.SessionFind.X86_64.ABI initial final ∧
      (∀ e ∈ trace, Discv5.SessionFind.X86_64.Granted authority initial e) ∧
      Discv5.SessionFind.X86_64.Frame initial final.mem := by
  obtain ⟨final, trace, completed, _, _, _⟩ := X86_64.discv5_session_find.equal.termination authority initial entry
  exact ⟨final, trace, find_checked_replay_lift entry baseEq completed, completed,
    X86_64.discv5_session_find.equal.reference authority initial final trace entry completed,
    X86_64.discv5_session_find.equal.abi authority initial final trace entry completed,
    (X86_64.discv5_session_find.equal.memorySafety authority initial final trace entry completed).1,
    (X86_64.discv5_session_find.equal.memorySafety authority initial final trace entry completed).2⟩



theorem find_member_shape (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.SessionFind.X86_64.instructions) :
    (Discv5.SessionFind.X86_64.observe s i).pc = s.rip ∧
      0 < (Discv5.SessionFind.X86_64.observe s i).length := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Discv5.SessionFind.X86_64.observe]

theorem equal_member_shape (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) :
    (Discv5.SessionFind.X86_64.observe s i).pc = s.rip ∧
      0 < (Discv5.SessionFind.X86_64.observe s i).length := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [Discv5.SessionFind.X86_64.observe]

theorem find_step_shape {base : Address} {s : Cpu} {i : Instr}
    (caller : Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem)
    (leaf : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i) :
    (Discv5.SessionFind.X86_64.observe s i).pc = s.rip ∧
      0 < (Discv5.SessionFind.X86_64.observe s i).length := by
  by_cases inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length
  · exact find_member_shape s i (find_local_member caller inside fetched)
  · have child : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i := by
      unfold Discv5.SessionFind.X86_64.fetch at fetched
      dsimp only at fetched
      rw [if_neg inside] at fetched
      exact fetched
    exact equal_member_shape s i (equal_member leaf child)


theorem find_events_away {base childStop stop : Address} {authority : Discv5.SessionFind.X86_64.Authority}
    {initial s t : Cpu} {events : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (run : Discv5.SessionFind.X86_64.Replay (findTarget base) childStop s events t)
    (frame : Discv5.SessionFind.X86_64.Frame initial s.mem)
    (grants : ∀ e ∈ events, Discv5.SessionFind.X86_64.Granted authority initial e)
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion initial stop) :
    ∀ e ∈ events, e.pc ≠ stop := by
  induction run with
  | done => simp
  | @next u v i tail live oldAway fetched rest ih =>
    have granted := grants _ (List.mem_cons_self ..)
    have caller := Discv5.SessionFind.X86_64.Frame.caller entry frame
    have leaf := Discv5.SessionFind.X86_64.Frame.callee entry frame
    rw [baseEq] at caller leaf
    have shape := find_step_shape caller leaf fetched
    have head : (Discv5.SessionFind.X86_64.observe u i).pc ≠ stop := by
      intro same
      have belongs := (granted.1 0 shape.2).1
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at belongs
      exact stopOutside (same ▸ belongs)
    have nextFrame := find_step_frame entry baseEq frame live fetched
      (fun p n h j hj => (granted.2.2 p n h j hj).1)
    have tailGrants : ∀ e ∈ tail, Discv5.SessionFind.X86_64.Granted authority initial e := by
      intro e member
      exact grants e (List.mem_cons_of_mem _ member)
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact head
    · exact ih nextFrame tailGrants e later


theorem find_replay_lift_at_stop {base childStop stop : Address}
    {authority : Discv5.SessionFind.X86_64.Authority} {initial s t : Cpu} {events : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (run : Discv5.SessionFind.X86_64.Replay (findTarget base) childStop s events t)
    (frame : Discv5.SessionFind.X86_64.Frame initial s.mem)
    (grants : ∀ e ∈ events, Discv5.SessionFind.X86_64.Granted authority initial e)
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion initial stop) :
    Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live oldAway fetched rest ih =>
    have granted := grants _ (List.mem_cons_self ..)
    have caller := Discv5.SessionFind.X86_64.Frame.caller entry frame
    have leaf := Discv5.SessionFind.X86_64.Frame.callee entry frame
    rw [baseEq] at caller leaf
    have shape := find_step_shape caller leaf fetched
    have agrees := find_step_agrees caller leaf fetched
    have head : u.rip ≠ stop := by
      intro same
      have belongs := (granted.1 0 shape.2).1
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, shape.1] at belongs
      exact stopOutside (same ▸ belongs)
    have nextFrame := find_step_frame entry baseEq frame live fetched
      (fun p n h j hj => (granted.2.2 p n h j hj).1)
    have tailGrants : ∀ e ∈ tail, Discv5.SessionFind.X86_64.Granted authority initial e := by
      intro e member
      exact grants e (List.mem_cons_of_mem _ member)
    rw [← agrees.2]
    exact .next live head agrees.1 (ih nextFrame tailGrants)

theorem find_checked_call_at_stop {base stop : Address}
    {authority : Discv5.SessionFind.X86_64.Authority} {initial : Cpu}
    (entry : Discv5.SessionFind.X86_64.Entry authority initial)
    (baseEq : initial.rip = findTarget base)
    (stopOutside : ¬Discv5.SessionFind.X86_64.CodeRegion initial stop) :
    ∃ final trace, Replay base stop initial trace final ∧
      Discv5.SessionFind.X86_64.Completed initial final trace ∧
      final.regs.rax = Discv5.SessionFind.X86_64.resultAddress initial ∧
      Discv5.SessionFind.X86_64.ABI initial final ∧
      (∀ e ∈ trace, Discv5.SessionFind.X86_64.Granted authority initial e) ∧
      Discv5.SessionFind.X86_64.Frame initial final.mem := by
  obtain ⟨final, trace, completed, _, _, _⟩ := X86_64.discv5_session_find.equal.termination authority initial entry
  have grants := (X86_64.discv5_session_find.equal.memorySafety authority initial final trace entry completed).1
  have run : Discv5.SessionFind.X86_64.Replay (findTarget base)
      (Discv5.SessionFind.X86_64.continuation initial) initial trace final := by
    simpa only [baseEq] using completed.1
  exact ⟨final, trace, find_replay_lift_at_stop entry baseEq run (fun _ _ => rfl) grants stopOutside,
    completed, X86_64.discv5_session_find.equal.reference authority initial final trace entry completed,
    X86_64.discv5_session_find.equal.abi authority initial final trace entry completed, grants,
    (X86_64.discv5_session_find.equal.memorySafety authority initial final trace entry completed).2⟩

end Discv5.SessionPut.X86_64
