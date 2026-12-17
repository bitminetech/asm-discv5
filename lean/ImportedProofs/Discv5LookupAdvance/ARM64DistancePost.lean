import ImportedProofs.Discv5LookupAdvance.ARM64DistanceEntry
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : State} {ys : List LookupDistances.ARM64.Access}

theorem distance_output (arg : DistanceInput l i j u)
    (ready : LookupDistances.ARM64.Entry u) (run : LookupDistances.ARM64.Completed u t ys)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers initial.mem d code progress j.val u.mem) :
    DistanceRegs l i j cand t := by
  have answer := ARM64.discv5_lookup_distances.equal.reference u t ys ready run
  have target := identity_value (s := u) data.table.header.target
  have remote := identity_value (s := u) (data.table.peer j cand here).id
  unfold LookupDistances.ARM64.targetValue LookupDistances.ARM64.remoteValue at answer
  rw [arg.bases.1,arg.bases.2,target,remote] at answer
  exact ⟨congrArg Prod.fst answer,congrArg Prod.snd answer⟩

theorem distance_frame (o : Start l i peers d code initial) (call : Handoff l code s u (childPC initial.pc .lookup_distances) (sitePC initial.pc 49))
    (ready : LookupDistances.ARM64.Entry u) (run : LookupDistances.ARM64.Completed u t ys) :
    Temporary l code u.mem t.mem := by
  have stable := (ARM64.discv5_lookup_distances.equal.memorySafety u t ys ready run).2.1
  have stackEq := call.distance_stack o
  intro q _ miss
  apply Crypto.ARM64.Imported.read8_of_cell
  apply stable q
  rw [stackEq]
  exact fun member => miss (child_nested o.space member)

theorem distance_return (ready : LookupDistances.ARM64.Entry u) (run : LookupDistances.ARM64.Completed u t ys) : Returned u t := by
  obtain ⟨pc,sp,live,saved,_⟩ := ARM64.discv5_lookup_distances.equal.abi u t ys ready run
  refine ⟨pc,sp,live,?_,LookupDistances.ARM64.distance_fixed ready run⟩
  intro r lo hi
  simp only [State.readReg64,saved r lo hi]

end Discv5.LookupAdvance.ARM64
