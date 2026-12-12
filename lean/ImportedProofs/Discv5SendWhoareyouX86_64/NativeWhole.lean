import ImportedProofs.Discv5SendWhoareyouX86_64.NativeChunks

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64

def Window (p : Program) {scope : BorrowScope} (env : Environment scope) (stop : Val)
    (start finish : Nat) (s out : Cpu) (events : List PublicEvent) : Prop :=
  ∃ trace, trace.map NativeEvent.publicView = events ∧ start + trace.length = finish ∧ NativeRun p env stop start s trace out

theorem Window.join {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {start split finish : Nat} {s mid out : Cpu} {events rest : List PublicEvent}
    (left : Window p env stop start split s mid events) (right : Window p env stop split finish mid out rest) :
    Window p env stop start finish s out (events ++ rest) := by
  obtain ⟨pre, av, first, a⟩ := left
  obtain ⟨post, bv, second, b⟩ := right
  rw [← first] at second b
  exact ⟨pre ++ post, by rw [List.map_append, av, bv], by simpa only [List.length_append, Nat.add_assoc] using second, a.append b⟩

theorem Window.of_length {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {start steps : Nat} {s out : Cpu} {events : List PublicEvent}
    (given : ∃ trace, trace.map NativeEvent.publicView = events ∧ trace.length = steps ∧ NativeRun p env stop start s trace out) :
    Window p env stop start (start + steps) s out events := by
  obtain ⟨trace, view, length, run⟩ := given
  exact ⟨trace, view, congrArg (start + ·) length, run⟩

def ThroughMask.publicView {p : Program} {s : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {c : Challenge} (run : ThroughMask p s scope env tick c) : List PublicEvent :=
  (scalarEvents Fragment.header.instructions s).map eventView ++
    [eventView (CallEvent .copyHeader p.base p.copy p.ctr p.send (Fragment.header.run s))] ++
    run.header.copied.observations.map copyView ++
    (scalarEvents Fragment.mask.instructions run.header.copied.result).map eventView ++
    [eventView (CallEvent .ctr p.base p.copy p.ctr p.send (Fragment.mask.run run.header.copied.result))] ++
    run.trace.map eventView

theorem ThroughMask.native {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) (links : LinkedTexts p) {env : Environment (p.scope s actual)}
    {tick : Nat} (run : ThroughMask p s (p.scope s actual) env tick challenge) :
    Window p env (s.mem.readSize .q s.regs.rsp) tick run.nextTick s run.result run.publicView := by
  have lead := Window.of_length (Scheduled.native entry links run.headerPath)
  have first := Window.of_length (Scheduled.native entry links run.firstCall)
  have copy := Window.of_length (CopySchedule.Scheduled.native entry links run.copyPath)
  have mask := Window.of_length (Scheduled.native entry links run.maskPath)
  have branch := Window.of_length (Scheduled.native entry links run.maskCall)
  obtain ⟨localEnv, mem, event, ctr⟩ := run.ctr
  unfold ThroughMask.nextTick
  let start := tick + (scalarEvents Fragment.header.instructions s).length + 1 + run.header.copied.observations.length +
    (scalarEvents Fragment.mask.instructions run.header.copied.result).length + 1
  have childWindow : Window p env (s.mem.readSize .q s.regs.rsp) start (start + run.trace.length)
      {called (Fragment.mask.run run.header.copied.result) p.ctr with mem := run.afterCall} run.result
      (run.trace.map eventView) := by
    rw [← run.childCpu]
    have called := CtrScheduledRun.native entry links mem event ctr run.ownership
    rw [Nat.add_zero] at called
    exact Window.of_length called
  simpa only [ThroughMask.publicView, List.map_cons, List.map_nil, List.append_assoc] using
    lead.join (first.join (copy.join (mask.join (branch.join childWindow))))

def Execution.publicView {p : Program} {s out : Cpu} {scope : BorrowScope} {env : Environment scope}
    {c : Challenge} (run : Execution p s out scope env c) : List PublicEvent :=
  run.mask.publicView ++
    (scalarEvents Fragment.iv.instructions run.mask.result).map eventView ++
    [eventView (CallEvent .copyIV p.base p.copy p.ctr p.send (Fragment.iv.run run.mask.result))] ++
    run.packet.iv.copy.observations.map copyView ++
    (scalarEvents Fragment.masked.instructions run.packet.iv.copy.result).map eventView ++
    [eventView (CallEvent .copyMasked p.base p.copy p.ctr p.send (Fragment.masked.run run.packet.iv.copy.result))] ++
    run.packet.masked.copy.observations.map copyView ++
    (scalarEvents Fragment.send.instructions run.packet.masked.copy.result).map eventView ++
    [eventView (CallEvent .sendPacket p.base p.copy p.ctr p.send (Fragment.send.run run.packet.masked.copy.result))] ++
    run.send.send.chunks.flatMap SendPath.Trace.publicView ++
    (scalarEvents Fragment.leave.instructions run.send.send.result).map eventView

theorem Execution.native {p : Program} {a : Authority} {actual : Nat} {s out : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) (links : LinkedTexts p) {env : Environment (p.scope s actual)}
    (run : Execution p s out (p.scope s actual) env challenge) :
    ∃ trace, trace.map NativeEvent.publicView = run.publicView ∧ trace.length = run.cost ∧ NativeRun p env (s.mem.readSize .q s.regs.rsp) 0 s trace out := by
  have mask := run.mask.native entry links
  have iv := Window.of_length (Scheduled.native entry links run.iv)
  have ivCall := Window.of_length (Scheduled.native entry links run.ivCall)
  have ivCopy := Window.of_length (CopySchedule.Scheduled.native entry links run.ivCopy)
  have masked := Window.of_length (Scheduled.native entry links run.masked)
  have maskedCall := Window.of_length (Scheduled.native entry links run.maskedCall)
  have maskedCopy := Window.of_length (CopySchedule.Scheduled.native entry links run.maskedCopy)
  have sendSetup := Window.of_length (Scheduled.native entry links run.sendSetup)
  have sendCall := Window.of_length (Scheduled.native entry links run.sendCall)
  have send := Window.of_length (SendPath.Scheduled.native entry links run.sendPath)
  have leave := Window.of_length (Scheduled.native entry links run.leave)
  have whole : Window p env (s.mem.readSize .q s.regs.rsp) 0 run.cost s out run.publicView := by
    simpa only [Execution.publicView, List.map_cons, List.map_nil, List.append_assoc] using
      mask.join (iv.join (ivCall.join (ivCopy.join (masked.join (maskedCall.join (maskedCopy.join
      (sendSetup.join (sendCall.join (send.join leave)))))))))
  obtain ⟨trace, view, size, native⟩ := whole
  exact ⟨trace, view, by simpa only [Nat.zero_add] using size, native⟩

theorem NativeRun.ownership {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s out : Cpu} {trace : List NativeEvent}
    (run : NativeRun p env stop tick s trace out) :
    ∀ e ∈ trace, CallAccess scope e.accesses := by
  induction run with
  | nil => simp
  | step _ _ _ _ _ _ owned _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | present
    · exact owned
    · exact ih e present

theorem NativeRun.first {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s out : Cpu} {trace : List NativeEvent}
    (run : NativeRun p env stop tick s trace out) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  induction run with
  | nil => simp
  | step _ before _ _ _ _ _ _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | present
    · exact before
    · exact ih e present

theorem NativeRun.unwritten {p : Program} {scope : BorrowScope} {env : Environment scope} {stop : Val}
    {tick : Nat} {s out : Cpu} {trace : List NativeEvent}
    (run : NativeRun p env stop tick s trace out) (x : Val)
    (peers : ∀ i state, (env.memory i state).read x = state.mem.read x)
    (untouched : ∀ e ∈ trace, ¬e.accesses.writes x) :
    out.mem.read x = s.mem.read x := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ frame _ _ _ ih =>
    exact (ih (fun e h => untouched e (List.mem_cons_of_mem _ h))).trans
      ((frame x (untouched _ List.mem_cons_self)).trans (peers _ _))

end Discv5.SendWhoareyou.X86_64
