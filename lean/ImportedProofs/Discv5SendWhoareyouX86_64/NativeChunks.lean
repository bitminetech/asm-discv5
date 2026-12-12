import ImportedProofs.Discv5SendWhoareyouX86_64.NativeRun

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Discv5.Reseed.X86_64 (wrapperAccesses wrapperAccesses_replace decoded_wrapper)

structure PublicEvent where
  pc : Val
  width : Nat
  access : AccessEvent

def NativeEvent.publicView (event : NativeEvent) : PublicEvent :=
  ⟨event.pc, event.op.len, event.accesses⟩

def eventView (e : Event) : PublicEvent :=
  ⟨e.1, e.2.1.len, ReportedAccess e.1 e.2.1 e.2.2⟩

def copyView (e : Discv5.Copy.X86_64.Observation) : PublicEvent :=
  ⟨e.fetch, e.width, CopySchedule.Accesses e⟩

def zeroView (e : Discv5.Zero.X86_64.Observation) : PublicEvent :=
  ⟨e.fetch, e.width, ZeroSchedule.Accesses e⟩

def bodyView (e : Discv5.Action.X86_64.Access) : PublicEvent :=
  ⟨e.pc, e.width, ⟨fun x => DataByte ⟨false, e.pc, e.width⟩ x ∨ ObservedByte (SendScalar.data e) false x,
    ObservedByte (SendScalar.data e) true, fun _ => False, fun _ => False⟩⟩

def SendPath.Trace.publicView : SendPath.Trace → List PublicEvent
  | .body _ events => events.map bodyView
  | .copy events => events.map copyView
  | .zero events => events.map zeroView

theorem Scheduled.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu} {challenge : Challenge}
    (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : List Event}
    (path : Scheduled p.base p.words env tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.map eventView ∧ trace.length = events.length ∧ NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | @next tick s out op data tail live fetch seen frame rights race rest ih =>
    obtain ⟨trace, publicTrace, size, later⟩ := ih
    refine ⟨_, ?_, by simp only [List.length_cons, size],
      .step (decoder := .caller) live (entry.return_outside_text (current := {s with mem := env.memory tick s}) links
        (show Decoder.fetch p {s with mem := env.memory tick s} .caller = some op from fetch))
        fetch ?_ ?_ frame rights race later⟩
    · simp only [List.map_cons, publicTrace, NativeEvent.publicView, eventView]
    · unfold Decoder.observe
      rw [wrapperAccesses_replace] at seen
      rw [seen]
      rfl
    · obtain ⟨_, decoded, _, _⟩ := fetch_parts fetch
      exact decoded_wrapper decoded

theorem CopySchedule.Scheduled.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : List Discv5.Copy.X86_64.Observation}
    {stop : Val} (path : CopySchedule.Scheduled p.copy stop env tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.map copyView ∧ trace.length = events.length ∧ NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | @next tick s out op tail live _ fetch frame rights race rest ih =>
    obtain ⟨trace, publicTrace, size, later⟩ := ih
    refine ⟨_, ?_, by simp only [List.length_cons, size],
      .step (decoder := .copy) live (entry.return_outside_text (current := {s with mem := env.memory tick s}) links
        (show Decoder.fetch p {s with mem := env.memory tick s} .copy = some op from fetch))
        fetch rfl ?_ frame rights race later⟩
    · simp only [List.map_cons, publicTrace, NativeEvent.publicView, copyView]
      congr 1
      rcases op with ⟨form, width⟩
      cases form <;> first | rfl | unfold Discv5.Copy.X86_64.observe
      split <;> first | rfl | (split <;> rfl)
    · unfold Discv5.Copy.X86_64.fetch at fetch
      dsimp only at fetch
      split at fetch
      · exact Discv5.Copy.X86_64.decode_member fetch
      · contradiction

theorem ZeroSchedule.Scheduled.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : List Discv5.Zero.X86_64.Observation}
    {stop : Val} (path : ZeroSchedule.Scheduled (Discv5.SendPacket.X86_64.zeroPC p.send) stop env tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.map zeroView ∧ trace.length = events.length ∧ NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | @next tick s out op tail live _ fetch frame rights race rest ih =>
    obtain ⟨trace, publicTrace, size, later⟩ := ih
    refine ⟨_, ?_, by simp only [List.length_cons, size],
      .step (decoder := .zero) live (entry.return_outside_text (current := {s with mem := env.memory tick s}) links
        (show Decoder.fetch p {s with mem := env.memory tick s} .zero = some op from fetch))
        fetch rfl ?_ frame rights race later⟩
    · simp only [List.map_cons, publicTrace, NativeEvent.publicView, zeroView]
      congr 1
      rcases op with ⟨form, width⟩
      cases form <;> first | rfl | unfold Discv5.Zero.X86_64.observe
      split <;> rfl
    · unfold Discv5.Zero.X86_64.fetch at fetch
      dsimp only at fetch
      split at fetch
      · exact ZeroSchedule.decode_member fetch
      · contradiction

theorem SendScalar.Scheduled.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : List Discv5.Action.X86_64.Access}
    {stop : Val} {kind : SendScalar.Body}
    (path : SendScalar.Scheduled kind (SendPath.bodyAddress p.send kind) stop env tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.map bodyView ∧ trace.length = events.length ∧ NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | @next tick s out op tail live _ fetch frame shape form rights race rest ih =>
    obtain ⟨trace, publicTrace, size, later⟩ := ih
    refine ⟨_, ?_, by simp only [List.length_cons, size],
      .step (decoder := .body kind) live (entry.return_outside_text (current := {s with mem := env.memory tick s}) links
        (show Decoder.fetch p {s with mem := env.memory tick s} (.body kind) = some op from fetch))
        fetch rfl ⟨shape, form⟩ frame rights race later⟩
    simp only [List.map_cons, publicTrace, NativeEvent.publicView, bodyView, ReportedAccess]
    congr 1
    have metadata := SendScalar.observe_metadata s op
    have pc : (Discv5.Action.X86_64.observe s op).pc = s.rip := congrArg Prod.fst metadata
    have width : (Discv5.Action.X86_64.observe s op).width = op.len := congrArg Prod.snd metadata
    simp only [pc, width]

theorem SendPath.ScheduledChunk.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : SendPath.Trace}
    (path : SendPath.ScheduledChunk env p.send tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.publicView ∧ trace.length = events.length ∧ NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  cases path with
  | body ran => exact SendScalar.Scheduled.native entry links ran
  | zero ran => exact ZeroSchedule.Scheduled.native entry links ran
  | copy ran =>
    rw [links.copyAlias] at ran
    exact CopySchedule.Scheduled.native entry links ran

theorem SendPath.Scheduled.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {tick : Nat} {events : List SendPath.Trace}
    (path : SendPath.Scheduled env p.send tick s events out) :
    ∃ trace, trace.map NativeEvent.publicView = events.flatMap SendPath.Trace.publicView ∧ trace.length = (events.map SendPath.Trace.length).sum ∧
      NativeRun p env (original.mem.readSize .q original.regs.rsp) tick s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | cons first _ ih =>
    obtain ⟨lead, le, n, prefixRun⟩ := SendPath.ScheduledChunk.native entry links first
    obtain ⟨tail, te, k, suffixRun⟩ := ih
    exact ⟨lead ++ tail, by simp only [List.map_append, le, te, List.flatMap_cons],
      by simp only [List.length_append, n, k, List.map_cons, List.sum_cons],
      prefixRun.append (n.symm ▸ suffixRun)⟩

theorem CtrScheduledRun.native {p : Program} {a : Authority} {actual : Nat} {original s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual original challenge) (links : LinkedTexts p)
    {env : Environment (p.scope original actual)} {start tick : Nat} {events : List Event}
    {a' : Authority} {scope : BorrowScope} {localEnv : Environment scope}
    (memory : ∀ i state, localEnv.memory i state = env.memory (start + i) state)
    (peers : ∀ i state, localEnv.event i state = env.event (start + i) state)
    (path : CtrScheduledRun p.ctr a' localEnv tick s events out)
    (rights : ∀ e ∈ events, CallAccess (p.scope original actual) (ReportedAccess e.1 e.2.1 e.2.2)) :
    ∃ trace, trace.map NativeEvent.publicView = events.map eventView ∧ trace.length = events.length ∧
      NativeRun p env (original.mem.readSize .q original.regs.rsp) (start + tick) s trace out := by
  induction path with
  | nil => exact ⟨[], rfl, rfl, .nil _ _⟩
  | @step tick s out routine op tail data live fetched form seen _ race rest ih =>
    obtain ⟨trace, publicTrace, size, later⟩ := ih (fun e there => rights e (List.mem_cons_of_mem _ there))
    have read : Decoder.fetch p {s with mem := env.memory (start + tick) s} (.mask routine) = some op := by
      rw [← memory]
      exact fetched
    have observed : (Decoder.mask routine).observe s op = some (ReportedAccess s.rip op data) := by
      unfold Decoder.observe
      rw [seen]
      rfl
    obtain ⟨effect, writes, applied⟩ :=
      mask_memory_effect op s (env.memory (start + tick) s) data form live seen
    have frame (x) (outside : ¬(ReportedAccess s.rip op data).writes x) :
        (X86.step op {s with mem := env.memory (start + tick) s}).mem.read x = (env.memory (start + tick) s).read x := by
      rw [applied, effect.frame _ _ (fun changes => outside (writes x changes))]
    have stable : ¬DataRace (ReportedAccess s.rip op data) (env.event (start + tick) s) := by
      rw [← peers]
      exact race
    rw [memory, ← Nat.add_assoc] at later
    exact ⟨_, by simp only [List.map_cons, publicTrace, NativeEvent.publicView, eventView],
      by simp only [List.length_cons, size], .step live (entry.return_outside_text (current := {s with mem := env.memory (start + tick) s}) links read) read observed form frame (rights _ List.mem_cons_self) stable later⟩

end Discv5.SendWhoareyou.X86_64
