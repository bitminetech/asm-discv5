import ImportedProofs.Discv5LookupAdvance.Permissions

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open RequestStart (vacant script skipped claim)

theorem selected_slot {l : Layout} {m : Memory} {j : Fin 32} {opt : Option (Fin 32)}
    (first : vacant l m = opt.map Fin.val)
    (hit : (.message j) ∈ script l m ∨ (.send j) ∈ script l m) : opt = some j := by
  have skip (n : Nat) : (.message j) ∉ skipped n ∧ (.send j) ∉ skipped n := by
    simp [skipped]
  unfold script at hit
  rw [first] at hit
  cases opt with
  | none => simp [ (skip 32).1,(skip 32).2] at hit
  | some k =>
    simp [k.isLt,(skip k.val).1,(skip k.val).2,claim] at hit
    subst j
    rfl

def planned (l : Layout) (i : Input) (peers : Peers) (initial : Memory)
    (d : SendMessage.Input) (pos : Nat) (trial : Attempt) (prior : Orders) :=
  let f := feed l i peers initial d prior
  ((requestArgs l i pos trial).message (f.counter+1) f.sequence).packet
    (recipient l i peers initial d prior pos)

theorem planned_packet {l : Layout} {i : Input} {peers : Peers} {initial m : Memory}
    {d : SendMessage.Input} {pos : Nat} {trial : Attempt} {prior : Orders}
    (now : Current l m (feed l i peers initial d prior)) :
    RequestStart.packet l (requestArgs l i pos trial) (recipient l i peers initial d prior pos) m =
      planned l i peers initial d pos trial prior := by
  rw [RequestStart.packet,RequestStart.message,RequestStart.next,now.1,now.2]
  rfl

end Discv5.LookupAdvance
