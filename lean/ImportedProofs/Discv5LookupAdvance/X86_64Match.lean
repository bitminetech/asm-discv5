import ImportedProofs.Discv5LookupAdvance.X86_64Comparable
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

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i peers' d' code other}

theorem request_public (same : Comparable c c') {pos trial prior}
    (mem : (.request pos trial prior) ∈ route i)
      (h : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
      (first : RequestStart.vacant l (byteView u.mem) = trial.allocated.map Fin.val)
      (current : Current l (byteView u.mem) (feed l i peers (byteView initial.mem) d prior))
      (h' : Handoff l code s' u' (childPC other.rip .request_start) (sitePC other.rip 51))
      (first' : RequestStart.vacant l (byteView u'.mem) = trial.allocated.map Fin.val)
      (current' : Current l (byteView u'.mem) (feed l i peers' (byteView other.mem) d' prior)) :
    RequestStart.X86_64.Comparable (c.request pos trial prior u) (c'.request pos trial prior u') := by
  refine ⟨(h.pc.trans ((congrArg (fun z => childPC z .request_start) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),first.trans first'.symm,?_,?_⟩
  · intro j hit
    have chosen := selected_slot first (.inl hit)
    have seq := (same.choices _ _ _ mem j chosen).1
    simp only [RequestStart.message,RequestStart.Args.message,current.2,current'.2,seq,and_self]
  · intro j hit
    have chosen := selected_slot first (.inr hit)
    obtain ⟨_,choice,links⟩ := same.choices _ _ _ mem j chosen
    refine ⟨?_,links u u'⟩
    rw [planned_packet current,planned_packet current']
    exact choice

end Discv5.LookupAdvance.X86_64
