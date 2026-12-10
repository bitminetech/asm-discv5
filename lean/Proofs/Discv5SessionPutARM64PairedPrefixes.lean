import Proofs.Discv5SessionPutARM64EntryPublicOriginalReturn
import Proofs.Discv5SessionPutARM64Prefix
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem paired_completed_prefixes {base stop : Address} {a b za zb : State} {full : List Access}
    (runA : Replay base stop a full za) (runB : Replay base stop b full zb)
    (stopA : za.pc = stop) (stopB : zb.pc = stop) :
    (∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys) ∧
    (∀ ua xs, Replay base stop a xs ua → xs.length < full.length → ∃ i, ua.status = .Running ∧ ua.pc ≠ stop ∧ (program base).fetchMem ua.mem ua.pc = some i) ∧
    (∀ ub ys, Replay base stop b ys ub → ys.length < full.length → ∃ i, ub.status = .Running ∧ ub.pc ≠ stop ∧ (program base).fetchMem ub.mem ub.pc = some i) ∧
    (∀ ua xs, Replay base stop a xs ua → xs.length ≤ full.length) ∧
    (∀ ub ys, Replay base stop b ys ub → ys.length ≤ full.length) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ua ub xs ys shortA shortB eq
    have bound := replay_bounded_by_stop shortA runA stopA
    obtain ⟨ma,preA,_⟩ := runA.prefix xs.length
    obtain ⟨mb,preB,_⟩ := runB.prefix xs.length
    have len : (full.take xs.length).length = xs.length := by simp [List.length_take, Nat.min_eq_left bound]
    have sameA := (replay_same_length shortA preA len.symm).2
    have sameB := (replay_same_length shortB preB (eq.symm.trans len.symm)).2
    exact sameA.trans sameB.symm
  · intro ua xs short h; exact replay_shorter_progress short runA h
  · intro ub ys short h; exact replay_shorter_progress short runB h
  · intro ua xs short; exact replay_bounded_by_stop short runA stopA
  · intro ub ys short; exact replay_bounded_by_stop short runB stopB
end Discv5.SessionPut.ARM64
