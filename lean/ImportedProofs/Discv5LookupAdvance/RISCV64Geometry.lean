import ImportedProofs.Discv5LookupAdvance.RISCV64Approach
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

variable {u : Machine} {dest stop : Address}

theorem Handoff.bounds (h : Handoff p l code s u dest stop) (o : Start p base l i peers d code initial) :
    (stackPointer u) = level l ∧ 112 ≤ (stackPointer u).toNat ∧ (stackPointer u).toNat % 16 = 0 := by
  have loc : (stackPointer u) = level l := by rw [stackPointer,h.sp]; rfl
  have height : (upper l).bytes = 112 := by unfold upper; rw [o.arch]
  have linkSize : l.linkBytes = 0 := by unfold Layout.linkBytes; rw [o.arch]; rfl
  rw [loc]
  refine ⟨rfl,?_,(o.envelope.child_aligned o.space).trans linkSize⟩
  rw [o.envelope.level_nat,height]
  omega

theorem Handoff.distance_stack (h : Handoff p l code s u dest stop) (o : Start p base l i peers d code initial) :
    LookupDistances.RISCV64.stack u = native (childFrame l) := by
  have height : (upper l).bytes = 112 := by unfold upper; rw [o.arch]
  change (⟨(stackPointer u) - BitVec.ofNat 64 112,112⟩ : Region) = ⟨l.sp,(upper l).bytes⟩
  have top := child_top l
  rw [height] at top
  rw [(h.bounds o).1,height,top]

theorem DistanceInput.bases (arg : DistanceInput l i j u) :
    (LookupDistances.RISCV64.targetId u).base = (lookupArea l i.lookup).base ∧
      (LookupDistances.RISCV64.remoteId u).base = (candidateArea l i.lookup j).base := by
  unfold LookupDistances.RISCV64.targetId LookupDistances.RISCV64.remoteId LogDistance.RISCV64.pointer LogDistance.RISCV64.rightPointer
  rw [arg.first,arg.second]
  exact ⟨rfl,rfl⟩

theorem DistanceInput.areas (arg : DistanceInput l i j u) (v : l.Valid d) :
    (LookupDistances.RISCV64.targetId u).Valid ∧
      (LookupDistances.RISCV64.remoteId u).Valid ∧
      ∀ q, (LookupDistances.RISCV64.targetId u).Contains q ∨ (LookupDistances.RISCV64.remoteId u).Contains q →
        l.stateArea.Contains q := by
  have target := target_region v i.lookup
  have peer := peer_region v i.lookup j
  have left : LookupDistances.RISCV64.targetId u = ⟨(lookupArea l i.lookup).base,32⟩ :=
    congrArg (fun z => (⟨z,32⟩ : Region)) arg.bases.1
  have right : LookupDistances.RISCV64.remoteId u = ⟨(candidateArea l i.lookup j).base,32⟩ :=
    congrArg (fun z => (⟨z,32⟩ : Region)) arg.bases.2
  rw [left,right]
  exact ⟨target.1,peer.1,fun q hit => hit.elim (target.2 q) (peer.2 q)⟩

end Discv5.LookupAdvance.RISCV64
