import Requirements.Discv5ShellSendRISCV64Linux
import Proofs.Discv5ShellSendRISCV64LinuxConcurrency

namespace Discv5.ShellSend.RISCV64.Linux

open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

theorem Replay.calls {place : Placement} {completion : Completion} {base stop : Address}
    {s t : Machine} {trace : List Observation} {effects : List Effect}
    (run : Replay place completion base stop s trace effects t) :
    observedCalls trace = effects.map Effect.call := by
  induction run with
  | done => rfl
  | ordinaryStep site _ ordinary _ _ _ _ _ _ ih =>
    simp only [observedCalls, List.filterMap_cons, observe, if_neg ordinary]
    exact ih
  | enterOS _ _ _ _ _ _ _ _ ih =>
    exact congrArg (List.cons _) ih
  | inChild _ _ _ ih => exact ih

private theorem delivery {place : Placement} {completion : Completion} {base stop : Address}
    {s t : Machine} {trace : List Observation} {effects : List Effect}
    {table : DescriptorTable} {socket : Socket} {action : Action} {status : UInt64} {event : SentEvent}
    (owns : Owns table socket) (run : Replay place completion base stop s trace effects t)
    (result : Result .linux socket action status event (decodedEffects socket effects)) :
    Delivered table socket action trace effects := by
  refine ⟨run.calls, ?_⟩
  cases decision : route .linux socket action with
  | rejected event =>
    have noEffects := (rejected_result decision result).2.2
    have none : effects = [] := by
      cases effects with
      | nil => rfl
      | cons => cases noEffects
    exact ⟨none, owns, rfl⟩
  | issue request =>
    obtain ⟨reply, valid, _, _, effectsEq⟩ := issued_result decision result
    have fields : request.descriptor = socket.descriptor ∧ request.identity = socket.identity := by
      cases action with
      | other => cases decision
      | send endpoint payload =>
        let dest := Discv5.ShellSockaddr.sockaddr .linux socket.family endpoint
        change (if dest.length = 0 then _ else _) = _ at decision
        split at decision
        · cases decision
        · cases Decision.issue.inj decision
          exact ⟨rfl, rfl⟩
    exact ⟨reply, effectsEq, .issue owns fields.1 fields.2, .complete owns valid, rfl⟩

private theorem publicMatch {left right : Placement} {table other : DescriptorTable} {socket second : Socket}
    {action next : Action} {c d : Completion} {s u t v : Machine}
    {trace alt : List Observation} {effects otherEffects : List Effect}
    (entry : Entry left table socket action s) (entry' : Entry right other second next u)
    (env : EnvironmentReady socket action c) (env' : EnvironmentReady second next d)
    (same : PublicEq s u socket second action next c d)
    (finished : Finished left c s t trace effects) (finished' : Finished right d u v alt otherEffects) :
    trace = alt := by
  obtain ⟨_, first⟩ := exactVerified entry env finished
  obtain ⟨_, secondRun⟩ := exactVerified entry' env' finished'
  have plan := first.trace
  rw [same.addresses, same.descriptor, same.family, same.shape, same.error] at plan
  exact plan.trans secondRun.trace.symm

private theorem resultStatus {abi : Discv5.ShellSockaddr.SockaddrABI} {socket : Socket}
    {action : Action} {status : UInt64} {event : SentEvent} {effects : List (Request × Completion)}
    (result : Result abi socket action status event effects) : status = 0 := by
  cases result <;> rfl

theorem equal : Equal requirements where
  reference := by
    intro place table socket action completion initial final trace effects entry env finished
    obtain ⟨_, result⟩ := exactVerified entry env finished
    exact result.reference
  abi := by
    intro place table socket action completion initial final trace effects entry env finished
    obtain ⟨_, result⟩ := exactVerified entry env finished
    exact ⟨finished.2, ⟨result.saved 0, result.stack, result.saved 1, result.saved 2,
      result.saved 3, result.saved 4, result.saved 5, result.saved 6⟩, result.frame⟩
  memorySafety := by
    intro place table socket action completion initial final trace effects entry env finished
    obtain ⟨_, result⟩ := exactVerified entry env finished
    exact ⟨result.authority, result.frame.memory⟩
  termination := by
    intro place table socket action completion initial entry env
    obtain ⟨result, verified⟩ := runVerified entry env
    refine ⟨result.machine, result.trace, result.effects, verified.complete, verified.count, ?_, ?_⟩
    · intro final trace effects finished
      exact finished.unique verified.complete
    · intro middle before first preRun
      obtain ⟨tail, late, append, _, _⟩ := verified.complete.1.prefix verified.complete.2 preRun
      have count := verified.count
      rw [append, List.length_append] at count
      omega
  concurrency := by
    intro place table socket action completion initial middle final before after first last entry env preRun suffix returned
    refine ⟨patchCut entry env preRun suffix returned, ?_⟩
    intro fd replacement allowed
    have finished : Finished place completion initial final (before ++ after) (first ++ last) :=
      ⟨preRun.append suffix, returned⟩
    obtain ⟨_, verified⟩ := exactVerified entry env finished
    obtain ⟨_, _, result⟩ := verified.reference
    exact delivery (peer_preserves_ownership entry.owns allowed) finished.1 result
  publicTrace := by
    intro left right table other socket second action next c d s t u v trace alt effects otherEffects
      entry entry' env env' same finished finished'
    exact ⟨publicMatch entry entry' env env' same finished finished',
      finished.2.trans ((congrArg (fun p => some p.caller) same.addresses).trans finished'.2.symm)⟩
  disclosure := by
    intro left right table other socket second action next c d s t u v trace alt effects otherEffects
      entry entry' env env' same finished finished'
    obtain ⟨_, first⟩ := exactVerified entry env finished
    obtain ⟨_, secondRun⟩ := exactVerified entry' env' finished'
    have a : readGPR t (r 10) = 0 := by
      obtain ⟨_, _, result⟩ := first.reference
      have status : UInt64.ofBitVec (readGPR t (r 10)) = 0 := resultStatus result
      exact congrArg UInt64.toBitVec status
    have b : readGPR v (r 10) = 0 := by
      obtain ⟨_, _, result⟩ := secondRun.reference
      have status : UInt64.ofBitVec (readGPR v (r 10)) = 0 := resultStatus result
      exact congrArg UInt64.toBitVec status
    have event := first.event
    rw [same.family, same.shape, same.error] at event
    exact ⟨a.trans b.symm, _, event, secondRun.event, first.frame.memory, secondRun.frame.memory⟩
  timing := by
    intro cost left right table other socket second action next c d s t u v trace alt effects otherEffects
      entry entry' env env' same finished finished'
    rw [publicMatch entry entry' env env' same finished finished']
  effects := by
    intro place table socket action completion initial final trace effects entry env finished
    obtain ⟨_, verified⟩ := exactVerified entry env finished
    obtain ⟨_, _, result⟩ := verified.reference
    exact delivery entry.owns finished.1 result

end Discv5.ShellSend.RISCV64.Linux

namespace RISCV64.Linux.discv5_shell_send

theorem equal : Discv5.Baseline.Equal Discv5.ShellSend.RISCV64.Linux.requirements :=
  Discv5.ShellSend.RISCV64.Linux.equal

#print axioms equal

end RISCV64.Linux.discv5_shell_send
