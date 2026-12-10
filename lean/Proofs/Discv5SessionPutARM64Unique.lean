import Proofs.Discv5SessionPutARM64Prefix
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Any two fetched replays that reach the same stop from the same entry are
identical, including the trace; neither may stop before the other. -/
theorem replay_completed_unique {base stop : Address} {s t u : State} {xs ys : List Access}
    (a : Replay base stop s xs t) (atStop : t.pc = stop)
    (b : Replay base stop s ys u) (otherAtStop : u.pc = stop) :
    t = u ∧ xs = ys := by
  have first := replay_bounded_by_stop a b otherAtStop
  have second := replay_bounded_by_stop b a atStop
  exact replay_same_length a b (Nat.le_antisymm first second)
end Discv5.SessionPut.ARM64
