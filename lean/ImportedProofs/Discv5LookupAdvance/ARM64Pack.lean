import ImportedProofs.Discv5LookupAdvance.ARM64Settle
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

def DistanceRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : State) :=
  s.readReg64 (.gpr 0) = (parameters l i j cand).distances ∧
  s.readReg64 (.gpr 1) = (parameters l i j cand).count

def RequestRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : State) :=
  s.readReg64 (.gpr 2) = (parameters l i j cand).kind ∧
  s.readReg64 (.gpr 3) = (parameters l i j cand).count ∧
  s.readReg64 (.gpr 4) = (parameters l i j cand).distances

theorem pack_kind (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) :
    packedTag (BitVec.ofNat 64 i.lookup.val) = (parameters l i j cand).kind := by
  exact BitVec.or_comm _ _

theorem load_parameters (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.pc 49) s)
    (distance : DistanceRegs l i j cand s) (guard : Guard initial s) :
    let t := tagged initial.pc (BitVec.ofNat 64 i.lookup.val) s
    Replay initial.pc (continuation initial) s (tagTrace initial.pc) t ∧
      Focus l i code initial j progress (sitePC initial.pc 53) t ∧
      RequestRegs l i j cand t ∧ t.mem = s.mem := by
  obtain ⟨path,ct⟩ := tag_run o.entry (h.toPinned.cursor o guard) h.tag
  exact ⟨path,⟨⟨⟨⟨ct.pc,h.sp,h.work,h.fixed,h.live,h.frame,h.lookup⟩,h.tag⟩,
    h.posReg,h.totalReg,h.heldReg⟩,h.atNode⟩,⟨pack_kind l i j cand,distance.2,distance.1⟩,rfl⟩

end Discv5.LookupAdvance.ARM64
