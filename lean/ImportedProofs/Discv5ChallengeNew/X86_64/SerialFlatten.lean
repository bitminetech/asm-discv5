import ImportedProofs.Discv5ChallengeNew.X86_64.Flatten

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Hash.X86_64 (noPeer)

private theorem no_peer_cpu (scope : BorrowScope) (tick : Nat) (v : Cpu) :
    {v with mem := (noPeer scope).memory tick v} = v := by
  cases v
  rfl

private theorem idle_retire {s v next out : Cpu} {sha d tick trace f i event}
    (live : v.ms = none) (before : v.rip ≠ continuation s)
    (loc : (familyRegion s sha f).Contains v.rip)
    (fetched : familyFetch s sha d f v = some i)
    (seen : familyReport f v i = some event)
    (exec : X86.step i v = next)
    (rest : NativePrefix s sha d (noPeer (scope s sha)) (tick + 1) next trace out) :
    NativePrefix s sha d (noPeer (scope s sha)) tick v (event :: trace) out :=
  .cons (f := f) live before loc
    (by simpa only [no_peer_cpu] using fetched)
    (by simpa only [no_peer_cpu] using seen)
    (by simpa only [no_peer_cpu] using exec) rest

private theorem serial_wrapper {s u t : Cpu} {sha d a tick trace} (entry : Entry s sha d a)
    (run : WrapperReplay s.rip (continuation s) u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map publicEvent) t := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | step live _ before _ fetched seen _ ih =>
    exact idle_retire (f := 0) live before (wrapper_location entry fetched) fetched
      (by simp only [familyReport, seen, Option.map_some]; rfl) rfl ih

private theorem serial_copy {s u t : Cpu} {sha d a tick trace stop} (entry : Entry s sha d a)
    (run : Copy.X86_64.Retires (copyBase s.rip) stop u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map copyEvent) t := by
  induction run generalizing tick with
  | done => exact .nil _ _
  | next live _ fetched _ ih =>
    have loc := copy_location entry fetched
    exact idle_retire (f := 1) live (beforeReturn (f := 1) entry loc) loc fetched rfl rfl ih

private theorem serial_find {s u t : Cpu} {sha d a tick trace stop} (entry : Entry s sha d a)
    (run : NodeFind.X86_64.Replay (nodeFindBase s.rip) stop u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map findEvent) t := by
  induction run generalizing tick with
  | done => exact .nil _ _
  | next live _ fetched _ ih =>
    rcases find_location entry fetched with loc | loc
    · exact idle_retire (f := 3) live (beforeReturn (f := 3) entry loc) loc fetched rfl rfl ih
    · exact idle_retire (f := 4) live (beforeReturn (f := 4) entry loc) loc fetched rfl rfl ih

private theorem serial_store {s u t : Cpu} {sha d a tick trace} (entry : Entry s sha d a)
    (run : StoreBE.X86_64.Retires (storeBase s.rip) trace u t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map storeEvent) t := by
  induction run generalizing tick with
  | stop => exact .nil _ _
  | next live fetched _ ih =>
    have loc := store_location entry fetched
    exact idle_retire (f := 5) live (beforeReturn (f := 5) entry loc) loc fetched rfl rfl ih

private theorem serial_random_path {s u t : Cpu} {sha d a tick trace} (entry : Entry s sha d a)
    (run : Random.X86_64.Path (randomBase s.rip) d u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map publicEvent) t := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | cons live _ _ fetched seen _ ih =>
    have loc := random_location entry fetched
    exact idle_retire (f := 2) live (beforeReturn (f := 2) entry loc) loc fetched
      (by simp only [familyReport, seen, Option.map_some]; rfl) rfl ih

private theorem serial_sha {s u t : Cpu} {sha d a tick trace} (entry : Entry s sha d a)
    (run : ObservedExecution sha u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map publicEvent) t := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | @cons v next out i data tail fetched loaded seen _ ih =>
    have loc := sha_location entry fetched
    unfold Crypto.X86_64.stepLoaded at loaded
    have live : v.ms = none := by
      cases h : v.ms with
      | none => rfl
      | some f =>
        simp only [Cpu.stopped, h, Option.isSome, Bool.not_true, Bool.false_eq_true, guard_false] at loaded
        cases loaded
    simp only [Cpu.stopped, live, Option.isSome, Bool.not_false, guard_true, pure_bind] at loaded
    rw [fetched] at loaded
    exact idle_retire (f := 6) live (beforeReturn (f := 6) entry loc) loc fetched
      (by simp only [familyReport, seen, Option.map_some]; rfl) (Option.some.inj loaded) ih

private theorem serial_random {s u t original : Cpu} {sha d a tick trace} (entry : Entry s sha d a)
    (run : Random.X86_64.Serial (randomBase s.rip) sha d original a u trace t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (trace.map publicEvent) t := by
  induction run generalizing tick with
  | done => exact .nil _ _
  | localRun head _ _ ih =>
    rw [List.map_append]
    exact (serial_random_path entry head).append (by simpa only [List.length_map] using ih)
  | digestRun head _ _ ih =>
    rw [List.map_append]
    exact (serial_sha entry head.execution).append (by simpa only [List.length_map] using ih)

theorem NativeChunk.serial {s u t : Cpu} {sha d a tick chunk} (entry : Entry s sha d a)
    (run : NativeChunk s sha d a u chunk t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u chunk.publicEvents t := by
  cases run with
  | wrapper path => exact serial_wrapper entry path.1
  | copy call path =>
    have retired := path.1
    rw [call.pc] at retired
    exact serial_copy entry retired
  | draw call path =>
    exact serial_random entry
      (_root_.X86_64.discv5_random.equal.effects _ _ _ _ _ _ _ (random_entry entry call) path).1
  | find call path =>
    have retired := path.1
    rw [call.pc] at retired
    exact serial_find entry retired
  | store _ _ path => exact serial_store entry path.retires

theorem NativeChain.serial {s u t : Cpu} {sha d a tick chunks} (entry : Entry s sha d a)
    (run : NativeChain s sha d a u chunks t) :
    NativePrefix s sha d (noPeer (scope s sha)) tick u (chunks.flatMap Chunk.publicEvents) t := by
  induction run generalizing tick with
  | done => exact .nil _ _
  | next head _ ih =>
    exact (head.serial entry).append (by simpa only [Chunk.public_length] using ih)

end Discv5.ChallengeNew.X86_64
