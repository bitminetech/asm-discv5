import Proofs.Discv5IDVerifyX86Complete

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (AccessEvent Authority BorrowScope CallAccess DataRace)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte Environment Event ReportedAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Discv5.Copy.X86_64 (Observation continuation)
open Discv5.Hash.X86_64 (allEvents instructionBound)
open Discv5.IDVerify.Supplier.X86_64 (acceptedBound)

abbrev InstructionObservation := Event ⊕ Observation

def InstructionObservation.access : InstructionObservation → AccessEvent
  | .inl (pc, i, data) => ReportedAccess pc i data
  | .inr e =>
    { reads := fun a => (∃ i < e.width, a = e.fetch + BitVec.ofNat 64 i) ∨
        ∃ p n, e.read = some (p, n) ∧ ∃ i < n, a = p + BitVec.ofNat 64 i
      writes := fun a => e.write = some a
      releases := fun _ => False
      changesProtection := fun _ => False }

private theorem copy_access {outer : BorrowScope} {e : Observation} (safe : CopyAccess outer e) :
    CallAccess outer (InstructionObservation.access (.inr e)) := by
  refine ⟨?_, safe.2.2, fun _ => id, fun _ => id⟩
  rintro a (⟨i, hi, rfl⟩ | ⟨p, n, read, i, hi, rfl⟩)
  · exact safe.1 i hi
  · exact safe.2.1 p n read i hi

def linkedTrace (events : List Event) : List InstructionObservation := events.map Sum.inl

def copyTrace (events : List Observation) : List InstructionObservation := events.map Sum.inr

theorem linked_trace_access {outer : BorrowScope} {events : List Event}
    (allowed : ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e) :
    ∀ e ∈ linkedTrace events, CallAccess outer (InstructionObservation.access e) := by
  intro e member
  obtain ⟨⟨pc, i, data⟩, ordinary, rfl⟩ := List.mem_map.mp member
  exact allowed (pc, i, data) ordinary

theorem copy_trace_access {outer : BorrowScope} {events : List Observation}
    (allowed : ∀ e ∈ events, CopyAccess outer e) :
    ∀ e ∈ copyTrace events, CallAccess outer (InstructionObservation.access e) := by
  intro e member
  obtain ⟨copy, ordinary, rfl⟩ := List.mem_map.mp member
  exact copy_access (allowed copy ordinary)

theorem CopyStage.observations {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {a : Authority} {part : Piece} {tick next : Nat} {s out : Cpu}
    (stage : CopyStage env base layout a part tick next s out)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority outer a) :
    ∃ mem body,
      let child := part.edge.enter layout base (execute part.setup s)
      let setup := part.callTrace layout s
      Crypto.X86_64.Linked.LinkedSchedule (family base layout) a env tick s setup {child with mem := mem} ∧
      CopySchedule env child.rip (continuation child) (tick + setup.length) {child with mem := mem} body out ∧
      next = tick + (linkedTrace setup ++ copyTrace body).length ∧
      (linkedTrace setup ++ copyTrace body).length = setup.length + (execute part.setup s).regs.rdx.toNat + 4 ∧
      (∀ e ∈ linkedTrace setup ++ copyTrace body, CallAccess outer (InstructionObservation.access e)) := by
  obtain ⟨m, body, prefixRun, copied, nextTick, counted, safe, _⟩ := stage.executed
  refine ⟨m, body, prefixRun, copied, ?_, ?_, ?_⟩
  · simpa only [linkedTrace, copyTrace, List.length_append, List.length_map, Nat.add_assoc] using nextTick
  · simp only [linkedTrace, copyTrace, List.length_append, List.length_map, counted, Nat.add_assoc]
  · intro e member
    exact (List.mem_append.mp member).elim
      (linked_trace_access (linked_schedule_access prefixRun rights) e)
      (copy_trace_access safe e)

def verifierSetupTrace (layout : LinkLayout) (s : Cpu) : List Event :=
  let ready := execute verifySetup s
  parentTrace verifySetup s ++ [(ready.rip, Edge.verify.branch layout,
    [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]

theorem VerifyStage.observations {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {caller callee : Authority} {tick : Nat} {initial hashed final : Cpu}
    (stage : VerifyStage env base layout caller callee tick initial hashed final) :
    ∃ entered prepared : Mem, ∃ returned events,
      let ready := execute verifySetup hashed
      let child := verifierCall layout base ready
      let prep := parentTrace verifySetup hashed
      let call := [(ready.rip, Edge.verify.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
      let combined := linkedTrace (verifierSetupTrace layout hashed ++ events ++ returnTrace returned)
      Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env tick hashed prep {ready with mem := prepared} ∧
      Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env (tick + prep.length)
        {ready with mem := prepared} call {child with mem := entered} ∧
      Crypto.X86_64.Linked.LinkedSchedule (Discv5.IDVerify.Supplier.X86_64.fullFamily child.rip)
        callee env (tick + prep.length + 1) {child with mem := entered} events returned ∧
      Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env (tick + prep.length + 1 + events.length)
        returned (returnTrace returned) final ∧
      (∀ e ∈ combined, CallAccess outer (InstructionObservation.access e)) ∧
      combined.length ≤ prep.length + 1 + acceptedBound + (returnTrace returned).length := by
  obtain ⟨prepared, entered, returned, events, prep, call, _, body, _, bound, _, tail, allowed⟩ := stage.run
  refine ⟨entered, prepared, returned, events, prep, call, body, tail, linked_trace_access allowed, ?_⟩
  simp only [linkedTrace, verifierSetupTrace, List.length_map, List.length_append, List.length_singleton]
  omega

theorem combined_access {outer : BorrowScope} {l r : List InstructionObservation}
    (lSafe : ∀ e ∈ l, CallAccess outer (InstructionObservation.access e))
    (rSafe : ∀ e ∈ r, CallAccess outer (InstructionObservation.access e)) :
    ∀ e ∈ l ++ r, CallAccess outer (InstructionObservation.access e) :=
  fun e h => (List.mem_append.mp h).elim (lSafe e) (rSafe e)

def CopyObserves {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (authority : Authority) (part : Piece) (tick next : Nat) (s out : Cpu)
    (trace : List InstructionObservation) : Prop :=
  let ready := execute part.setup s
  let child := part.edge.enter layout base ready
  let setup := part.callTrace layout s
  ∃ mem body,
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) authority env tick s setup {child with mem := mem} ∧
    CopySchedule env child.rip (continuation child) (tick + setup.length) {child with mem := mem} body out ∧
    trace = linkedTrace setup ++ copyTrace body ∧
    next = tick + trace.length ∧ trace.length = setup.length + ready.regs.rdx.toNat + 4 ∧
    (∀ e ∈ trace, CallAccess outer (InstructionObservation.access e))

theorem CopyStage.reports {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {authority : Authority} {part : Piece} {tick next : Nat} {s out : Cpu}
    (stage : CopyStage env base layout authority part tick next s out)
    (rights : Crypto.HMACSHA256.X86_64.ScopedAuthority outer authority) :
    ∃ trace, CopyObserves env base layout authority part tick next s out trace := by
  obtain ⟨mem, body, prefixRun, copied, ticks, length, access⟩ := stage.observations rights
  exact ⟨_, mem, body, prefixRun, copied, rfl, ticks, length, access⟩

def HashObserves {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) (tick next : Nat)
    (before hashed : Cpu) (trace : List InstructionObservation) : Prop :=
  let child := Edge.digest.enter layout base (execute digestSetup before)
  ∃ mem events, ∃ held : ∀ p, (Discv5.Hash.X86_64.scope child 155 (hashAddress layout base) sha keccak).protected p →
    outer.protected p,
  ∃ owned : ∀ p, (Discv5.Hash.X86_64.scope child 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
    let all := allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 events
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env tick before
      (hashCallerTrace layout before) {child with mem := mem} ∧
    Discv5.Hash.X86_64.Runs (hashAddress layout base) sha keccak shaWord keccakWord {child with mem := mem}
      hashed 155 (narrowEnvironment env held owned) (tick + (hashCallerTrace layout before).length) events ∧
    mem.readSize .q (child.regs.get .rsp) = base + 0x82#64 ∧
    trace = linkedTrace (hashCallerTrace layout before ++ all) ∧ next = tick + trace.length ∧
    trace.length ≤ (hashCallerTrace layout before).length + instructionBound child ∧
    child.regs.get .rcx = 0#64 ∧
    (∀ e ∈ all, Discv5.Hash.X86_64.AllowedEvent outer e) ∧
    (∀ e ∈ trace, CallAccess outer (InstructionObservation.access e))

def VerifyObserves {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller callee : Authority) (tick : Nat) (hashed final : Cpu) (trace : List InstructionObservation) : Prop :=
  let ready := execute verifySetup hashed
  let child := verifierCall layout base ready
  let prep := parentTrace verifySetup hashed
  let call := [(ready.rip, Edge.verify.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
  ∃ entered prepared : Mem, ∃ returned events,
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env tick hashed prep {ready with mem := prepared} ∧
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env (tick + prep.length)
      {ready with mem := prepared} call {child with mem := entered} ∧
    Crypto.X86_64.Linked.LinkedSchedule (Discv5.IDVerify.Supplier.X86_64.fullFamily child.rip)
      callee env (tick + prep.length + 1) {child with mem := entered} events returned ∧
    Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env (tick + prep.length + 1 + events.length)
      returned (returnTrace returned) final ∧
    trace = linkedTrace (verifierSetupTrace layout hashed ++ events ++ returnTrace returned) ∧
    trace.length ≤ prep.length + 1 + acceptedBound + (returnTrace returned).length ∧
    (∀ e ∈ trace, CallAccess outer (InstructionObservation.access e))

theorem VerifyStage.reports {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {caller callee : Authority} {tick : Nat} {initial hashed final : Cpu}
    (stage : VerifyStage env base layout caller callee tick initial hashed final) :
    ∃ trace, VerifyObserves env base layout caller callee tick hashed final trace := by
  obtain ⟨entered, prepared, returned, events, prep, call, body, tail, access, cost⟩ := stage.observations
  exact ⟨_, entered, prepared, returned, events, prep, call, body, tail, rfl, cost, access⟩

def instructionBudget : Nat := 50 + 171 + 25334 + acceptedBound

private theorem copy_report_cost {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {a : Authority} {part : Piece} {start tick next : Nat}
    {initial s t : Cpu} {trace : List InstructionObservation}
    (ran : CopyPrefix env base layout a start initial part tick s)
    (live : initial.ms = none) (reported : CopyObserves env base layout a part tick next s t trace) :
    trace.length = part.setup.length + 1 + part.byteCount + 4 := by
  obtain ⟨_, _, _, _, _, _, count, _⟩ := reported
  rw [count, Piece.callTrace, List.length_append, parent_trace_length, List.length_singleton]
  have pointer := (ran.pointers live).count
  change (execute part.setup s).regs.rdx = _ at pointer
  rw [pointer, BitVec.toNat_ofNat]
  cases part <;> rfl

private theorem return_trace_bound (s : Cpu) : (returnTrace s).length ≤ 11 := by
  unfold returnTrace statusTrace
  by_cases zero : s.regs.get .rax = 0
  · simp only [if_pos zero, List.append_nil, List.length_append, parent_trace_length]
    decide +kernel
  · simp only [if_neg zero, List.length_append, parent_trace_length]
    decide +kernel

private theorem verify_report_cost {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {a b : Authority} {tick : Nat} {s t : Cpu}
    {trace : List InstructionObservation} (reported : VerifyObserves env base layout a b tick s t trace) :
    trace.length ≤ 5 + acceptedBound + 11 := by
  obtain ⟨_, _, returned, _, _, _, _, _, _, budget, _⟩ := reported
  rw [parent_trace_length] at budget
  have tail := return_trace_bound returned
  have setup : verifySetup.length = 4 := by decide +kernel
  omega

private theorem hash_report_cost {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {a : Authority}
    {shaWord keccakWord : UInt32} {tick next : Nat} {s t : Cpu} {trace : List InstructionObservation}
    (reported : HashObserves env base layout a sha keccak shaWord keccakWord tick next s t trace) :
    trace.length ≤ 5 + 25334 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cost, select, _, _⟩ := reported
  rw [instructionBound, if_pos select, hashCallerTrace, List.length_append, parent_trace_length,
    List.length_singleton] at cost
  exact cost

structure ObservedInvocation {outer : BorrowScope} (env : Environment outer) (base : Val) (layout : LinkLayout)
    (caller verifier : Authority) (sha keccak : Val) (shaWord keccakWord : UInt32) (tick : Nat)
    (initial final : Cpu) (trace : List InstructionObservation) : Prop where
  stages : ∃ domain challenge ephemeral before hashed td tc te tf tv d c e r h v,
    CopyObserves env base layout caller .domain tick td initial domain d ∧
    CopyObserves env base layout caller .challenge td tc domain challenge c ∧
    CopyObserves env base layout caller .ephemeral tc te challenge ephemeral e ∧
    CopyObserves env base layout caller .destination te tf ephemeral before r ∧
    HashObserves env base layout caller sha keccak shaWord keccakWord tf tv before hashed h ∧
    VerifyObserves env base layout caller verifier tv hashed final v ∧
    trace = d ++ c ++ e ++ r ++ h ++ v
  result : Complete initial final
  budget : trace.length ≤ instructionBudget

theorem observed_from_reports {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller verifier : Authority}
    {shaWord keccakWord : UInt32} {tick td tc te tf tv : Nat}
    {initial domain challenge ephemeral before hashed final : Cpu} {dt ct et rt ht vt : List InstructionObservation}
    (live : initial.ms = none)
    (d : CopyStage env base layout caller .domain tick td initial domain)
    (c : CopyStage env base layout caller .challenge td tc domain challenge)
    (e : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (ds : CopyObserves env base layout caller .domain tick td initial domain dt)
    (cs : CopyObserves env base layout caller .challenge td tc domain challenge ct)
    (es : CopyObserves env base layout caller .ephemeral tc te challenge ephemeral et)
    (rs : CopyObserves env base layout caller .destination te tf ephemeral before rt)
    (hs : HashObserves env base layout caller sha keccak shaWord keccakWord tf tv before hashed ht)
    (vs : VerifyObserves env base layout caller verifier tv hashed final vt)
    (completed : Complete initial final) :
    ObservedInvocation env base layout caller verifier sha keccak shaWord keccakWord tick initial final
      (dt ++ ct ++ et ++ rt ++ ht ++ vt) := by
  have dSize := copy_report_cost (start := tick) (.start (initial := initial)) live ds
  have cSize := copy_report_cost (.challenge d) live cs
  have eSize := copy_report_cost (.ephemeral (.challenge d) c) live es
  have rSize := copy_report_cost (.destination (.ephemeral (.challenge d) c) e) live rs
  have hSize := hash_report_cost hs
  have vSize := verify_report_cost vs
  refine ⟨⟨domain, challenge, ephemeral, before, hashed, td, tc, te, tf, tv, dt, ct, et, rt, ht, vt,
      ds, cs, es, rs, hs, vs, rfl⟩, completed, ?_⟩
  simp only [instructionBudget, List.length_append, dSize, cSize, eSize, rSize]
  change 171 + 29 + ht.length + vt.length ≤ 50 + 171 + 25334 + acceptedBound
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem observed_invocation {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller hashAuthority verifyAuthority : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial : Cpu}
    (copies : CopiesLoader outer base layout caller initial)
    (hashCaller : HashCaller outer base layout caller sha keccak initial)
    (hashLoader : DigestLoader outer hashAuthority (hashAddress layout base) sha keccak
      (base + 0x82#64) shaWord keccakWord initial)
    (verifyCaller : VerifierCaller outer base layout caller initial)
    (verifyLoader : VerifierPlacement outer verifyAuthority base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial verifyAuthority initial.mem)
    (result : ResultPlacement initial) :
    ∃ final trace, ObservedInvocation env base layout caller verifyAuthority sha keccak shaWord keccakWord tick
      initial final trace := by
  obtain ⟨td, tc, te, tf, domain, challenge, ephemeral, before, hashed, final, d, c, e, r, _,
    ⟨mem, body, held, owned, setup, digest, link, cost, access, verify⟩, completed⟩ :=
      run_from_loader (env := env) (tick := tick) copies hashCaller hashLoader verifyCaller verifyLoader resident result
  obtain ⟨dt, ds⟩ := d.reports copies.rights
  obtain ⟨ct, cs⟩ := c.reports copies.rights
  obtain ⟨et, es⟩ := e.reports copies.rights
  obtain ⟨rt, rs⟩ := r.reports copies.rights
  obtain ⟨vt, vs⟩ := verify.reports
  let child := Edge.digest.enter layout base (execute digestSetup before)
  let all := allEvents (hashAddress layout base) sha keccak {child with mem := mem} 155 body
  let next := tf + (hashCallerTrace layout before).length + all.length
  let ht := linkedTrace (hashCallerTrace layout before ++ all)
  have hs : HashObserves env base layout caller sha keccak shaWord keccakWord tf next before hashed ht := by
    refine ⟨mem, body, held, owned, setup, digest, link, rfl, ?_, ?_, ?_, access, ?_⟩
    · simp [next, ht, linkedTrace, Nat.add_assoc]
    · simpa only [ht, linkedTrace, List.length_append, List.length_map, Nat.add_le_add_iff_left] using cost
    · exact (digest_setup_effect before r.result.live).selector
    · apply linked_trace_access
      intro event h
      exact (List.mem_append.mp h).elim (linked_schedule_access setup copies.rights event) (access event)
  exact ⟨_, _, observed_from_reports copies.live d c e ds cs es rs hs vs completed⟩

theorem ObservedInvocation.access {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller verifier : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial final : Cpu} {trace : List InstructionObservation}
    (run : ObservedInvocation env base layout caller verifier sha keccak shaWord keccakWord tick initial final trace) :
    ∀ e ∈ trace, CallAccess outer (InstructionObservation.access e) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d, c, e, r, h, v, hd, hc, he, hr, hh, hv, rfl⟩ := run.stages
  obtain ⟨_, _, _, _, _, _, _, a⟩ := hd
  obtain ⟨_, _, _, _, _, _, _, b⟩ := hc
  obtain ⟨_, _, _, _, _, _, _, f⟩ := he
  obtain ⟨_, _, _, _, _, _, _, g⟩ := hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, j⟩ := hh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, k⟩ := hv
  exact combined_access (combined_access (combined_access (combined_access (combined_access a b) f) g) j) k

theorem ObservedInvocation.raceFree {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller verifier : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial final : Cpu} {trace : List InstructionObservation}
    (run : ObservedInvocation env base layout caller verifier sha keccak shaWord keccakWord tick initial final trace) :
    ∀ e ∈ trace, ∀ step cpu, ¬DataRace (InstructionObservation.access e) (env.event step cpu) := by
  intro e member step cpu
  exact Crypto.Baseline.borrow_accesses_race_free _ _ _ (run.access e member) (env.permitted step cpu)

theorem instruction_effects (e : InstructionObservation) :
    (∀ p, ¬(InstructionObservation.access e).releases p) ∧
    (∀ p, ¬(InstructionObservation.access e).changesProtection p) := by
  rcases e with ⟨pc, i, data⟩ | copy
  · exact ⟨fun _ => id, fun _ => id⟩
  · exact ⟨fun _ => id, fun _ => id⟩

end Discv5.IDVerify.X86_64
