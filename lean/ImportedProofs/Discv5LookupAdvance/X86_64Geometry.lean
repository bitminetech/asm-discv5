import ImportedProofs.Discv5LookupAdvance.X86_64Approach
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {u : Cpu} {dest stop : Address}

theorem Handoff.bounds (h : Handoff l code s u dest stop) (o : Start l i peers d code initial) :
    u.regs.rsp = level l ∧ 64 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat % 16 = 8 := by
  have loc : u.regs.rsp = level l := h.sp
  have height : (upper l).bytes = 64 := by unfold upper; rw [o.arch]
  have linkSize : l.linkBytes = 8 := by unfold Layout.linkBytes; rw [o.arch]; rfl
  rw [loc]
  refine ⟨rfl,?_,(o.envelope.child_aligned o.space).trans linkSize⟩
  rw [o.envelope.level_nat,height]
  omega

theorem Handoff.distance_stack (h : Handoff l code s u dest stop) (o : Start l i peers d code initial) :
    LookupDistances.X86_64.stack u = native (childFrame l) := by
  have height : (upper l).bytes = 64 := by unfold upper; rw [o.arch]
  change (⟨u.regs.rsp - BitVec.ofNat 64 64,64⟩ : Region) = ⟨l.sp,(upper l).bytes⟩
  have top := child_top l
  rw [height] at top
  rw [(h.bounds o).1,height,top]

theorem DistanceInput.bases (arg : DistanceInput l i j u) :
    (LookupDistances.X86_64.targetId u).base = (lookupArea l i.lookup).base ∧
      (LookupDistances.X86_64.remoteId u).base = (candidateArea l i.lookup j).base := by
  exact ⟨arg.first,arg.second⟩

theorem DistanceInput.areas (arg : DistanceInput l i j u) (v : l.Valid d) :
    (LookupDistances.X86_64.targetId u).Valid ∧
      (LookupDistances.X86_64.remoteId u).Valid ∧
      ∀ q, (LookupDistances.X86_64.targetId u).Contains q ∨ (LookupDistances.X86_64.remoteId u).Contains q →
        l.stateArea.Contains q := by
  have target := target_region v i.lookup
  have peer := peer_region v i.lookup j
  have left : LookupDistances.X86_64.targetId u = ⟨(lookupArea l i.lookup).base,32⟩ :=
    congrArg (fun z => (⟨z,32⟩ : Region)) arg.bases.1
  have right : LookupDistances.X86_64.remoteId u = ⟨(candidateArea l i.lookup j).base,32⟩ :=
    congrArg (fun z => (⟨z,32⟩ : Region)) arg.bases.2
  rw [left,right]
  exact ⟨target.1,peer.1,fun q hit => hit.elim (target.2 q) (peer.2 q)⟩

end Discv5.LookupAdvance.X86_64
