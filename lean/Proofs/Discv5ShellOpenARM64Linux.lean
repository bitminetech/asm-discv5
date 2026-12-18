import Requirements.Discv5ShellOpenARM64Linux

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)
open Discv5.ShellReceive.ARM64.Linux (ambient patch)

variable {ep : UDPEndpoint} {owner : Nat} {r : ResourceState} {c : Exchange}
  {s t u z : State} {trace other : List Observation} {effects actual : List Receipt}

theorem certified (a : Admissible ep owner r c s) (done : Finished s c t trace effects) :
    Guided s c s trace effects t ∧ effects = nativeTrace generic (scratch s) ep c ∧
    Preserved s t ∧ Storage s t trace ∧ inspect s t = resultView ep (reference .linux ep c.replies).output := by
  obtain ⟨v, obs, ⟨run, pc⟩, _, abi, frame, output, tail⟩ := execute a.1 a.2.1 a.2.2
  have canonical : Finished s c v obs (nativeTrace generic (scratch s) ep c) := ⟨run.replay, pc⟩
  obtain ⟨rfl, rfl, rfl⟩ := canonical.unique done
  refine ⟨run, rfl, ⟨abi, run.replay.ambient, fun _ keep => run.replay.keptReg keep⟩,
    ⟨run.replay.traceWithin a.1 ?_, frame, tail⟩, output⟩
  intro receipt member
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
  exact ⟨op, rfl⟩

theorem native (a : Admissible ep owner r c s) (done : Finished s c t trace effects) :
    Native ep owner r c s effects := by
  obtain ⟨corr, safe⟩ := nativeProof generic (scratch s) a.2.1
  obtain ⟨final, _, published⟩ := safe.issued
  obtain ⟨slot, owns, token⟩ := published.posix (owner := owner) rfl
  rw [(certified a done).2.1]
  refine ⟨rfl, corr, safe, ⟨final, published, slot, owns, token, published.basic⟩, ?_, (bounded ep c.replies).2⟩
  simpa only [nativeTrace, List.length_map] using (bounded ep c.replies).1

theorem paired (pair : Paired ep owner r c s u t z trace other effects actual) :
    trace = other ∧ inspect s t = inspect u z ∧ t.readReg64 .x0 = z.readReg64 .x0 ∧ effects = actual := by
  obtain ⟨a, b, same, left, right⟩ := pair
  obtain ⟨one, log, abi, _, result⟩ := certified a left
  obtain ⟨two, log', abi', _, result'⟩ := certified b right
  have sp : s.sp = u.sp := congrArg Layout.sp same
  have requests : effects = actual := by rw [log, log', scratch, scratch, localBase, localBase, sp]
  exact ⟨one.public two same (congrArg Layout.pc same) requests left.2 right.2,
    result.trans result'.symm, abi.1.result.trans abi'.1.result.symm, requests⟩

theorem equal : Equal requirements where
  reference := by
    intro ep owner r c s t trace effects a done
    obtain ⟨_, _, abi, _, out⟩ := certified a done
    obtain ⟨_, _, _, ⟨_, published, _⟩, _⟩ := native a done
    exact ⟨abi.1.result.trans published.basic.1.symm, published.basic.1, out⟩
  abi := fun _ _ _ _ _ _ _ _ a done => (certified a done).2.2.1
  memorySafety := fun _ _ _ _ _ _ _ _ a done => (certified a done).2.2.2.1
  termination := by
    intro ep owner r c s a
    obtain ⟨t, trace, ⟨run, pc⟩, bound, _⟩ := execute a.1 a.2.1 a.2.2
    have done : Finished s c t trace (nativeTrace generic (scratch s) ep c) := ⟨run.replay, pc⟩
    refine ⟨t, trace, _, done, bound, fun _ _ _ alt => done.unique alt, ?_⟩
    intro mid pre used path
    obtain ⟨suffix, rest, steps, eff, replay⟩ := path.extend done.1 done.2
    refine ⟨?_, ?_, suffix, rest, steps, eff, replay⟩
    · rw [steps, List.length_append] at bound
      omega
    · intro o member
      exact (certified a done).2.2.2.1.1 o (by rw [steps]; exact List.mem_append_left _ member)
  concurrency := by
    constructor
    · intro ep owner r c s a u trace effects run addr byte away _
      exact run.commute a.1 away byte
    · intro ep owner r c s other a slot token
      exact ⟨a.1, ⟨a.2.1.ready.peer slot token, a.2.1.close⟩, a.2.2⟩
  publicTrace := fun _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).1
  disclosure := fun _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).2
  timing := by
    intro cost ep owner r c s u t z trace other effects actual pair
    rw [(paired pair).1]
  effects := fun _ _ _ _ _ _ _ _ a done => native a done


end Discv5.ShellOpen.ARM64.Linux
