import ImportedProofs.Discv5LookupAdvance.X86_64Settle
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

def DistanceRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Cpu) :=
  s.regs.rax = (parameters l i j cand).distances ∧
  s.regs.rdx = (parameters l i j cand).count

def RequestRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Cpu) :=
  s.regs.rdx = (parameters l i j cand).kind ∧
  s.regs.rcx = (parameters l i j cand).count ∧
  s.regs.r8 = (parameters l i j cand).distances

theorem pack_kind (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) :
    packedTag (BitVec.ofNat 64 i.lookup.val) = (parameters l i j cand).kind := by
  exact BitVec.or_comm _ _

theorem load_parameters (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.rip 43) s)
    (distance : DistanceRegs l i j cand s) (guard : Guard initial s) :
    let t := tagged initial.rip (BitVec.ofNat 64 i.lookup.val) s
    Replay initial.rip (continuation initial) s (tagTrace initial.rip (outer l).base) t ∧
      Focus l i code initial j progress (sitePC initial.rip 48) t ∧
      RequestRegs l i j cand t ∧ (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨path,ct⟩ := tag_run o.entry (h.toPinned.cursor o guard) h.tag
  rw [h.toPinned.slot_base o] at path
  exact ⟨path,⟨⟨⟨⟨ct.pc,h.sp,h.work,h.fixed,h.live,h.frame,h.lookup⟩,h.tag⟩,
    h.posReg,h.totalReg,h.heldReg⟩,h.atNode⟩,⟨pack_kind l i j cand,distance.2,distance.1⟩,rfl⟩

end Discv5.LookupAdvance.X86_64
