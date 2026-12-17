import ImportedProofs.Discv5LookupAdvance.Choices
import ImportedProofs.Discv5LookupStart.Permissions

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open LookupAdvance (initialFeed feed planned Current Unchanged)

theorem Mutation.counters {l : Layout} {k : Fin 4} {m t : Memory}
    {code : Address → Prop} {d : SendMessage.Input} (g : Space l d code)
    (e : Mutation l (lookupArea l k) m t) :
    initialFeed l t d = initialFeed l m d := by
  classical
  let u : Memory := { t with cells := fun q => if Reply.Data l q then m.cells q else t.cells q }
  have same : LookupAdvance.Unchanged l m u := by
    intro q hit
    apply Crypto.ARM64.Imported.read8_of_cell
    simp only [u,if_pos hit]
  have edit : LookupEdit l code k u t := by
    constructor
    intro q _ _ miss
    by_cases hit : Reply.Data l q
    · exact (e q hit (fun b => miss b)).trans (same q hit).symm
    · apply Crypto.ARM64.Imported.read8_of_cell
      simp only [u,if_neg hit]
  have c : Current l m (initialFeed l m d) := ⟨rfl,rfl⟩
  have endState := (c.stable same g.valid).lookup edit g
  unfold initialFeed
  exact congrArg₂ (LookupAdvance.Feed.mk d) endState.1 endState.2

end Discv5.LookupStart
