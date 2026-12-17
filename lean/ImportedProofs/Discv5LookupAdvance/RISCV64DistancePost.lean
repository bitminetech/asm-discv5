import ImportedProofs.Discv5LookupAdvance.RISCV64DistanceEntry
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Machine} {ys : LookupDistances.RISCV64.Transcript}

theorem distance_output (arg : DistanceInput l i j u)
    (ready : LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances)) (run : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys)
    (here : i.candidates[j.val]? = some cand)
    (data : Round l i peers (ramView p initial) d code progress j.val (ramView p u)) :
    DistanceRegs l i j cand t := by
  have answer := RISCV64.discv5_lookup_distances.equal.reference p u (childPC base .lookup_distances) t ys ready run
  have target := identity_value (s := u) data.table.header.target
  have remote := identity_value (s := u) (data.table.peer j cand here).id
  unfold LookupDistances.RISCV64.recordedTarget LookupDistances.RISCV64.recordedRemote at answer
  rw [arg.bases.1,arg.bases.2,target,remote] at answer
  exact ⟨congrArg Prod.fst answer,congrArg Prod.snd answer⟩

theorem distance_frame (o : Start p base l i peers d code initial) (call : Handoff p l code s u (childPC base .lookup_distances) (sitePC base 54))
    (ready : LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances)) (run : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys) :
    Temporary l code (ramView p u) (ramView p t) := by
  have stable := (RISCV64.discv5_lookup_distances.equal.memorySafety p u (childPC base .lookup_distances) t ys ready run).2.2
  have stackEq := call.distance_stack o
  intro q hit miss
  have frame := stable (p.physical q) (by
    rintro ⟨b,hb,same⟩
    change (LookupDistances.RISCV64.stack u).Contains b at hb
    rw [stackEq] at hb
    have area := child_nested o.space hb
    have owned : footprint l code b := area.elim (fun v => .inr (.inl v))
      (fun v => .inr (.inr (.inl v)))
    have id := o.linear.unique q b hit owned same
    exact miss (id.symm ▸ area))
  exact congrArg (fun v => Option.getD v 0) frame

theorem distance_return (ready : LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances)) (run : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys) : Returned u t := by
  obtain ⟨pc,sp,saved,kept⟩ := RISCV64.discv5_lookup_distances.equal.abi p u (childPC base .lookup_distances) t ys ready run
  exact ⟨pc,sp,saved,Prod.ext (kept.registers .x3 rfl) (kept.registers .x4 rfl)⟩

end Discv5.LookupAdvance.RISCV64
