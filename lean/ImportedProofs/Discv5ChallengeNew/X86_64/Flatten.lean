import ImportedProofs.Discv5ChallengeNew.X86_64.NativePrefix

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

def Chunk.publicEvents : Chunk → List PublicEvent
  | .wrapper events | .draw _ events => events.map publicEvent
  | .copy _ events => events.map copyEvent
  | .find events => events.map findEvent
  | .store events => events.map storeEvent

theorem Chunk.public_length (c : Chunk) : c.publicEvents.length = c.cycles := by
  cases c <;> simp [Chunk.publicEvents, Chunk.cycles]

theorem beforeReturn {s v : Cpu} {sha d a} {f : Family} (entry : Entry s sha d a)
    (loc : (familyRegion s sha f).Contains v.rip) : v.rip ≠ continuation s := by
  intro eq
  apply entry.externalReturn
  exact ⟨_, List.getElem_mem _, eq ▸ loc⟩

theorem WrapperSchedule.native {s u t : Cpu} {sha d a env tick trace}
    (entry : Entry s sha d a) (run : WrapperSchedule s.rip (continuation s) (scope := scope s sha) env tick u trace t) :
    NativePrefix s sha d env tick u (trace.map publicEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | step live before fetched step seen _ _ _ ih =>
    have loc := wrapper_location entry fetched
    exact .cons (f := 0) live before loc fetched (by simp only [familyReport, seen, Option.map_some]; rfl) step ih

theorem localSchedule_native {s u t : Cpu} {sha d a env tick trace}
    (entry : Entry s sha d a)
    (run : Random.X86_64.Schedule (randomBase s.rip) d (scope := scope s sha) env tick u trace t) :
    NativePrefix s sha d env tick u (trace.map publicEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | cons live fetched step seen _ _ _ ih =>
    have loc := random_location entry fetched
    exact .cons (f := 2) live (beforeReturn (f := 2) entry loc) loc fetched (by simp only [familyReport, seen, Option.map_some]; rfl) step ih

theorem shaSchedule_native {s u t : Cpu} {sha d a env tick trace}
    (entry : Entry s sha d a)
    (run : Crypto.X86_64.ScheduledExecution sha (scope := scope s sha) env tick u trace t) :
    NativePrefix s sha d env tick u (trace.map publicEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | @cons tick v next out i data tail fetched loaded seen _ _ _ ih =>
    have loc := sha_location entry fetched
    unfold Crypto.X86_64.stepLoaded at loaded
    have live : v.ms = none := by
      cases h : v.ms with
      | none => rfl
      | some f =>
        simp only [Cpu.stopped, h, Option.isSome, Bool.not_true, Bool.false_eq_true, guard_false] at loaded
        cases loaded
    simp only [Cpu.stopped, live, Option.isSome, Bool.not_false, guard_true, pure_bind] at loaded
    simp only [live] at fetched
    rw [fetched] at loaded
    exact .cons (f := 6) live (beforeReturn (f := 6) entry loc) loc
      (by simpa only [live] using fetched)
      (by simp only [familyReport, seen, Option.map_some]; rfl)
      (by simpa only [live] using Option.some.inj loaded) ih

theorem wholeSchedule_native {s u t : Cpu} {sha d a env tick trace} (entry : Entry s sha d a)
    (run : Random.X86_64.WholeSchedule (randomBase s.rip) sha d (scope := scope s sha) env tick u trace t) :
    NativePrefix s sha d env tick u (trace.map publicEvent) t := by
  induction run with
  | done => exact .nil _ _
  | localRun head _ ih =>
    rw [List.map_append]
    exact (localSchedule_native entry head).append (by simpa only [List.length_map] using ih)
  | digestRun head _ ih =>
    rw [List.map_append]
    exact (shaSchedule_native entry head).append (by simpa only [List.length_map] using ih)

theorem CopySchedule.native {s u t : Cpu} {sha d a env tick trace stop}
    (entry : Entry s sha d a)
    (run : CopySchedule (scope := scope s sha) env (copyBase s.rip) stop tick u trace t) :
    NativePrefix s sha d env tick u (trace.map copyEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | step live _ fetched seen step _ _ _ ih =>
    have loc := copy_location entry fetched
    exact .cons (f := 1) live (beforeReturn (f := 1) entry loc) loc fetched
      (congrArg (fun e => some (copyEvent e)) seen) step ih

theorem FindSchedule.native {s u t : Cpu} {sha d a env tick trace stop}
    (entry : Entry s sha d a)
    (run : FindSchedule (scope := scope s sha) env (nodeFindBase s.rip) stop tick u trace t) :
    NativePrefix s sha d env tick u (trace.map findEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | step live _ fetched seen step _ _ _ ih =>
    rcases find_location entry fetched with loc | loc
    · exact .cons (f := 3) live (beforeReturn (f := 3) entry loc) loc fetched
        (congrArg (fun e => some (findEvent e)) seen) step ih
    · exact .cons (f := 4) live (beforeReturn (f := 4) entry loc) loc fetched
        (congrArg (fun e => some (findEvent e)) seen) step ih

theorem StoreSchedule.native {s u t : Cpu} {sha d a env tick trace}
    (entry : Entry s sha d a)
    (run : StoreSchedule (scope := scope s sha) env (storeBase s.rip) tick u trace t) :
    NativePrefix s sha d env tick u (trace.map storeEvent) t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched seen step _ _ _ ih =>
    have loc := store_location entry fetched
    exact .cons (f := 5) live (beforeReturn (f := 5) entry loc) loc fetched
      (congrArg (fun e => some (storeEvent e)) seen) step ih

theorem ScheduledChunk.native {s u t : Cpu} {sha d a env tick c} (entry : Entry s sha d a)
    (run : ScheduledChunk s sha d env tick u c t) :
    NativePrefix s sha d env tick u c.publicEvents t := by
  cases run with
  | wrapper path => exact path.native entry
  | copy path => exact path.native entry
  | draw path => exact wholeSchedule_native entry path
  | find path => exact path.native entry
  | store path => exact path.native entry

theorem ScheduledChain.native {s u t : Cpu} {sha d a env tick chunks} (entry : Entry s sha d a)
    (run : ScheduledChain s sha d env tick u chunks t) :
    NativePrefix s sha d env tick u (chunks.flatMap Chunk.publicEvents) t := by
  induction run with
  | done => exact .nil _ _
  | next head _ ih =>
    exact (head.native entry).append (by simpa only [Chunk.public_length] using ih)

end Discv5.ChallengeNew.X86_64
