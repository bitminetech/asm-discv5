import ImportedProofs.Discv5ChallengeNew.X86_64.Flatten

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

def publicAccess (event : PublicEvent) : AccessEvent where
  reads p := DataByte ⟨false, event.1, event.2.1⟩ p ∨ ObservedByte event.2.2 false p
  writes := ObservedByte event.2.2 true
  releases _ := False
  changesProtection _ := False

private theorem native_public {scope : BorrowScope} {events : List Event}
    (audit : Random.X86_64.Audited scope events) :
    ∀ e ∈ events.map publicEvent, CallAccess scope (publicAccess e) := by
  intro e present
  obtain ⟨raw, seen, rfl⟩ := List.mem_map.mp present
  exact audit raw seen

private theorem copy_public {scope : BorrowScope} {observation : Copy.X86_64.Observation}
    (audit : CallAccess scope (copyAccess observation)) :
    CallAccess scope (publicAccess (copyEvent observation)) := by
  refine ⟨?_, fun p h => audit.2.1 p (copyWrites observation h), ?_, ?_⟩
  · intro p h
    exact audit.1 p (h.elim Or.inl (copyReads observation))
  · simp [publicAccess]
  · simp [publicAccess]

private theorem find_public {scope : BorrowScope} {observation : NodeFind.X86_64.Access}
    (audit : CallAccess scope (findAccess observation)) :
    CallAccess scope (publicAccess (findEvent observation)) := by
  refine ⟨?_, fun p h => audit.2.1 p (findWrites observation h), ?_, ?_⟩
  · intro p h
    exact audit.1 p (h.elim Or.inl (findReads observation))
  · simp [publicAccess]
  · simp [publicAccess]

private theorem store_public {scope : BorrowScope} {observation : StoreBE.X86_64.Observation}
    (audit : CallAccess scope (storeAccess observation)) :
    CallAccess scope (publicAccess (storeEvent observation)) := by
  exact copy_public (observation := ⟨observation.fetch, observation.width, observation.read, observation.write⟩)
    audit

private theorem serial_public {s u v start : Cpu} {site : DrawSite} {sha d a trace}
    (entry : Entry s sha d a) (call : RandomCall site s u)
    (serial : Random.X86_64.Serial (randomBase s.rip) sha d u a start trace v) :
    ∀ e ∈ trace.map publicEvent, CallAccess (scope s sha) (publicAccess e) := by
  have lift {events : List Event}
      (audit : Random.X86_64.Audited (Random.X86_64.scope (randomBase s.rip) sha u) events) :
      ∀ e ∈ events.map publicEvent, CallAccess (scope s sha) (publicAccess e) := by
    intro event found
    have grant := native_public audit event found
    refine ⟨?_, fun p h => call.exclusive entry (grant.2.1 p h), grant.2.2.1, grant.2.2.2⟩
    intro p seen
    exact (grant.1 p seen).elim (call.shared entry) (fun h => .inr (call.exclusive entry h))
  intro event found
  induction serial with
  | done => cases found
  | localRun _ audit _ ih | digestRun _ audit _ ih =>
    rw [List.map_append, List.mem_append] at found
    exact found.elim (lift audit event) ih

theorem NativeChunk.audit {s u v : Cpu} {sha d a c} (entry : Entry s sha d a)
    (path : NativeChunk s sha d a u c v) :
    ∀ e ∈ c.publicEvents, CallAccess (scope s sha) (publicAccess e) := by
  cases path with
  | wrapper run => exact native_public run.2
  | copy call run =>
    intro e found
    obtain ⟨o, seen, rfl⟩ := List.mem_map.mp found
    exact copy_public (copy_access entry call run o seen)
  | draw call run =>
    exact serial_public entry call
      (_root_.X86_64.discv5_random.equal.effects _ _ _ _ _ _ _ (random_entry entry call) run).1
  | find call run =>
    intro e found
    obtain ⟨o, seen, rfl⟩ := List.mem_map.mp found
    exact find_public (find_access entry call run o seen)
  | store call _ run =>
    intro e found
    obtain ⟨o, seen, rfl⟩ := List.mem_map.mp found
    exact store_public (store_access entry call run o seen)

theorem NativeChain.audit {s u v : Cpu} {sha d a trace} (entry : Entry s sha d a)
    (path : NativeChain s sha d a u trace v) :
    ∀ e ∈ trace.flatMap Chunk.publicEvents, CallAccess (scope s sha) (publicAccess e) := by
  intro e member
  induction path with
  | done => cases member
  | next chunk _ ih =>
    rw [List.flatMap_cons, List.mem_append] at member
    exact member.elim (chunk.audit entry e) ih

end Discv5.ChallengeNew.X86_64
