import ImportedProofs.Discv5ChallengeNew.X86_64.StoreNative

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

private theorem random_parent_audit {site : DrawSite} {s u : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : RandomCall site s u)
    (inner : Random.X86_64.Audited (Random.X86_64.scope (randomBase s.rip) sha u) events) :
    Random.X86_64.Audited (scope s sha) events := by
  intro event present
  have grant := inner event present
  refine ⟨?_, fun p write => call.exclusive entry (grant.2.1 p write), grant.2.2.1, grant.2.2.2⟩
  intro p read
  rcases grant.1 p read with shared | exclusive
  · exact call.shared entry shared
  · exact .inr (call.exclusive entry exclusive)

private theorem random_schedule {site : DrawSite} {s original u t : Cpu} {sha d a} {events}
    (entry : Entry s sha d a) (call : RandomCall site s original)
    (serial : Random.X86_64.Serial (randomBase s.rip) sha d original a u events t)
    (env : Environment (scope s sha)) (tick : Nat) (m : Mem)
    (kept : KeepsBorrowed (scope s sha) u.mem.read m.read) :
    ∃ final, Random.X86_64.WholeSchedule (randomBase s.rip) sha d env tick
      {u with mem := m} events {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  induction serial generalizing tick m with
  | done => exact ⟨m, .done _ _, kept⟩
  | localRun path audit _ ih =>
    obtain ⟨next, localRun, same⟩ := path.scheduled env (random_parent_audit entry call audit) tick m kept
    obtain ⟨final, rest, keptFinal⟩ := ih _ next same
    exact ⟨final, .localRun localRun rest, keptFinal⟩
  | digestRun child audit _ ih =>
    obtain ⟨next, childRun, same⟩ :=
      child.execution.schedule env (random_parent_audit entry call audit) tick m kept
    obtain ⟨final, rest, keptFinal⟩ := ih _ next same
    exact ⟨final, .digestRun childRun rest, keptFinal⟩

inductive ScheduledChunk (s : Cpu) (sha : Val) (d : UInt32) (env : Environment (scope s sha)) :
    Nat → Cpu → Chunk → Cpu → Prop
  | wrapper : WrapperSchedule s.rip (continuation s) env tick u events t →
      ScheduledChunk s sha d env tick u (.wrapper events) t
  | copy : CopySchedule env (copyBase s.rip) (s.rip + BitVec.ofNat 64 site.resume) tick u events t →
      ScheduledChunk s sha d env tick u (.copy site events) t
  | draw : Random.X86_64.WholeSchedule (randomBase s.rip) sha d env tick u events t →
      ScheduledChunk s sha d env tick u (.draw site events) t
  | find : FindSchedule env (nodeFindBase s.rip) (s.rip + 183#64) tick u events t →
      ScheduledChunk s sha d env tick u (.find events) t
  | store : StoreSchedule env (storeBase s.rip) tick u events t →
      ScheduledChunk s sha d env tick u (.store events) t

inductive ScheduledChain (s : Cpu) (sha : Val) (d : UInt32) (env : Environment (scope s sha)) :
    Nat → Cpu → List Chunk → Cpu → Prop
  | done : ScheduledChain s sha d env tick u [] u
  | next : ScheduledChunk s sha d env tick u e v → ScheduledChain s sha d env (tick + e.cycles) v trace t →
      ScheduledChain s sha d env tick u (e :: trace) t

theorem NativeChunk.schedule {s u t : Cpu} {sha d a chunk} (entry : Entry s sha d a)
    (path : NativeChunk s sha d a u chunk t) (env : Environment (scope s sha)) (tick : Nat)
    (m : Mem) (kept : KeepsBorrowed (scope s sha) u.mem.read m.read) :
    ∃ final, ScheduledChunk s sha d env tick {u with mem := m} chunk {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  cases path with
  | wrapper run =>
    obtain ⟨final, replay, same⟩ := run.1.schedule env run.2 tick m kept
    exact ⟨final, .wrapper replay, same⟩
  | copy call run =>
    have path := run.1
    rw [call.pc] at path
    obtain ⟨final, replay, same⟩ := copy_schedule entry path call.forward
      (copy_access entry call run) env tick m kept
    rw [call.link] at replay
    exact ⟨final, .copy replay, same⟩
  | draw call run =>
    have serial := (_root_.X86_64.discv5_random.equal.effects _ _ _ _ _ _ _ (random_entry entry call) run).1
    obtain ⟨final, replay, same⟩ := random_schedule entry call serial env tick m kept
    exact ⟨final, .draw replay, same⟩
  | find call run =>
    have path := run.1
    rw [call.pc] at path
    obtain ⟨final, replay, same⟩ := find_schedule entry path call.forward call.frame
      (find_access entry call run) (fun o h p => find_write_stack entry call run o h (p := p)) env tick m kept
    rw [call.link] at replay
    exact ⟨final, .find replay, same⟩
  | store call forward run =>
    have grant := (_root_.X86_64.discv5_store_be.equal.memorySafety _ _ _ _ (store_entry entry call) run).1
    obtain ⟨final, replay, same⟩ := store_schedule entry run.retires forward
      (fun o h => ⟨store_access entry call run o h, (grant o h).1⟩) env tick m kept
    exact ⟨final, .store replay, same⟩

theorem NativeChain.schedule {s u t : Cpu} {sha d a trace} (entry : Entry s sha d a)
    (path : NativeChain s sha d a u trace t) (env : Environment (scope s sha)) (tick : Nat)
    (m : Mem) (kept : KeepsBorrowed (scope s sha) u.mem.read m.read) :
    ∃ final, ScheduledChain s sha d env tick {u with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  induction path generalizing tick m with
  | done => exact ⟨m, .done, kept⟩
  | next chunk _ ih =>
    obtain ⟨middle, first, same⟩ := chunk.schedule entry env tick m kept
    obtain ⟨final, tail, endSame⟩ := ih _ middle same
    exact ⟨final, .next first tail, endSame⟩

end Discv5.ChallengeNew.X86_64
