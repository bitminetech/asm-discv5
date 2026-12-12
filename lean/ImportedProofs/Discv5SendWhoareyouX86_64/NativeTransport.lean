import ImportedProofs.Discv5SendWhoareyouX86_64.Serial

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Discv5.Reseed.X86_64 (wrapperAccesses wrapperAccesses_replace wrapper_effect)

theorem Decoder.observe_replace (d : Decoder) (s : Cpu) (op : Instr) (m : Mem) :
    d.observe {s with mem := m} op = d.observe s op := by
  cases d with
  | caller => simp only [observe, wrapperAccesses_replace]
  | mask _ => simp only [observe, ctr_accesses_overlay]
  | body _ => simp only [observe, SendScalar.observe_overlay]
  | copy => rfl
  | zero => rfl

theorem Decoder.known_replace (d : Decoder) (s : Cpu) (op : Instr) (m : Mem) :
    d.known {s with mem := m} op ↔ d.known s op := by
  cases d <;> simp only [known, wrapperAccesses_replace, SendScalar.observe_overlay]

theorem Decoder.fetch_transfer {p : Program} {a : Authority} {actual : Nat} {initial s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual initial challenge) {m : Mem}
    {d : Decoder} {op : Instr} {access : AccessEvent}
    (loaded : d.fetch p s = some op) (observed : d.observe s op = some access)
    (rights : CallAccess (p.scope initial actual) access)
    (held : KeepsBorrowed (p.scope initial actual) s.mem.read m.read) :
    d.fetch p {s with mem := m} = some op := by
  cases d with
  | caller =>
    unfold observe at observed
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp observed
    exact fetch_replace loaded (fun x atByte => held x (rights.1 x (.inl atByte)))
  | copy =>
    apply CopySchedule.bytes_overlay loaded
    intro i within
    exact held _ (.inl (.inr (.inl (caller_region_contains_offset
      ⟨p.copy, 9⟩ entry.copyCode i within))))
  | mask routine =>
    change routine.fetch p.ctr {s with mem := m} = some op
    rw [routine.fetch_agrees p.ctr held
      (fun i bound => .inl (.inr (.inr (.inl ⟨routine, i, bound, rfl⟩))))]
    exact loaded
  | body kind =>
    have code : SendPath.CodeBorrow (p.scope initial actual)
        (SendPath.bodyAddress p.send kind) kind.image.length :=
      match kind with
      | .sendPacket => entry.child_code.send
      | .reserveAction => entry.child_code.action
    have same := SendScalar.Body.memory_overlay (body := kind) (base := SendPath.bodyAddress p.send kind)
      (m := m) (n := s.mem) (fun i within => held _ (code i within).1)
    simpa only [fetch, SendScalar.Body.fetch, same] using loaded
  | zero =>
    apply ZeroSchedule.bytes_overlay loaded
    intro i within
    exact held _ (entry.child_code.zero i within).1

private theorem step_from_effect {scope : BorrowScope} {s : Cpu} {m : Mem} {op : Instr}
    {data : List DataAccess} (held : KeepsBorrowed scope s.mem.read m.read)
    (witness : ∃ effect : MemoryEffect,
      (∀ x, effect.touches x → ObservedByte data true x) ∧
      (X86.step op s).mem = effect.apply s.mem ∧
      X86.step op {s with mem := m} = {X86.step op s with mem := effect.apply m}) :
    ∃ n, X86.step op {s with mem := m} = {X86.step op s with mem := n} ∧
      KeepsBorrowed scope (X86.step op s).mem.read n.read ∧
      ∀ x, ¬(ReportedAccess s.rip op data).writes x → n.read x = m.read x := by
  obtain ⟨effect, written, old, new⟩ := witness
  refine ⟨effect.apply m, new, ?_, fun x outside => effect.frame _ _ (fun changed => outside (written x changed))⟩
  rw [old]
  exact effect.keeps held

theorem Decoder.step_transfer {scope : BorrowScope} {d : Decoder} {s : Cpu} {m : Mem} {op : Instr}
    {access : AccessEvent} (live : s.ms = none) (seen : d.observe s op = some access)
    (known : d.known s op) (rights : CallAccess scope access) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ n, X86.step op {s with mem := m} = {X86.step op s with mem := n} ∧
      KeepsBorrowed scope (X86.step op s).mem.read n.read ∧
      ∀ x, ¬access.writes x → n.read x = m.read x := by
  have reads (data : List DataAccess) (reports : access = ReportedAccess s.rip op data) :
      ReadsAgree data s.mem m := fun x hit => held x (rights.1 x (reports ▸ .inr hit))
  cases d with
  | caller =>
    unfold observe at seen
    obtain ⟨data, form, rfl⟩ := Option.map_eq_some_iff.mp seen
    exact step_from_effect held (wrapper_effect known live form (reads data rfl))
  | mask _ =>
    unfold observe at seen
    obtain ⟨data, form, rfl⟩ := Option.map_eq_some_iff.mp seen
    exact step_from_effect held (mask_step_memory op s m data known live form (reads data rfl))
  | body _ =>
    have eq := (Option.some.inj seen).symm
    rw [eq]
    exact step_from_effect held (wrapper_effect known.1 live known.2 (reads _ eq))
  | copy =>
    change some (CopySchedule.Accesses (Discv5.Copy.X86_64.observe s op)) = some access at seen
    obtain rfl := Option.some.inj seen
    exact ⟨_, CopySchedule.step_overlay live known rights held⟩
  | zero =>
    change some (ZeroSchedule.Accesses (Discv5.Zero.X86_64.observe s op)) = some access at seen
    obtain rfl := Option.some.inj seen
    exact ⟨_, ZeroSchedule.step_overlay live known rights held⟩

theorem NativeRun.transport {p : Program} {a : Authority} {actual : Nat} {initial s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual initial challenge)
    {source target : Environment (p.scope initial actual)} {stop : Val} {tick : Nat}
    {trace : List NativeEvent} (run : NativeRun p source stop tick s trace out) {m : Mem}
    (held : KeepsBorrowed (p.scope initial actual) s.mem.read m.read) :
    ∃ n, NativeRun p target stop tick {s with mem := m} trace {out with mem := n} ∧
      KeepsBorrowed (p.scope initial actual) out.mem.read n.read := by
  induction run generalizing m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step tick s out d op access tail live before loaded seen known _ rights _ later ih =>
    let current := {s with mem := m}
    let old := source.memory tick s
    let incoming := target.memory tick current
    have incomingHeld : KeepsBorrowed (p.scope initial actual) old.read incoming.read := by
      intro x owned
      exact (target.keeps tick current x owned).trans ((held x owned).trans (source.keeps tick s x owned).symm)
    have fromOld : d.observe {s with mem := old} op = some access :=
      (d.observe_replace s op old).trans seen
    have loaded' := d.fetch_transfer entry loaded fromOld rights incomingHeld
    obtain ⟨middle, stepped, related, frame⟩ := d.step_transfer (s := {s with mem := old})
      live fromOld ((d.known_replace s op old).2 known) rights incomingHeld
    obtain ⟨final, rest, agrees⟩ := ih related
    refine ⟨final, .step (decoder := d) live before loaded'
      ((d.observe_replace s op m).trans seen) ((d.known_replace s op m).2 known)
      ?_ rights (borrow_accesses_race_free _ _ _ rights (target.permitted tick current)) ?_, agrees⟩
    · change ∀ x, ¬access.writes x → (X86.step op {s with mem := incoming}).mem.read x = incoming.read x
      rw [show X86.step op {s with mem := incoming} = _ from stepped]
      exact frame
    · change NativeRun p target stop (tick + 1) (X86.step op {s with mem := incoming}) tail _
      rw [show X86.step op {s with mem := incoming} = _ from stepped]
      exact rest

theorem Entry.concurrent {p : Program} {a : Authority} {actual : Nat} {s serial concurrent : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {env : Environment (p.scope s actual)} {trace observed : List NativeEvent}
    (alone : Serial p actual s serial trace) (together : Complete p env s concurrent observed) :
    observed = trace ∧ concurrent = {serial with mem := concurrent.mem} ∧
      KeepsBorrowed (p.scope s actual) serial.mem.read concurrent.mem.read ∧
      publication s concurrent challenge := by
  obtain ⟨m, carried, kept⟩ := alone.1.transport entry (target := env) (m := s.mem) (fun _ _ => rfl)
  have returned : ({serial with mem := m} : Cpu).rip = s.mem.readSize .q s.regs.rsp := alone.2
  obtain ⟨rfl, rfl⟩ := together.1.unique links carried together.2 returned
  exact ⟨rfl, rfl, kept, (entry.correct links together).2.2.1⟩

end Discv5.SendWhoareyou.X86_64
