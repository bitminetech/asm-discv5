import ImportedProofs.Discv5OnNodes.ScanDisclosure
import ImportedProofs.Discv5OnNodes.X86_64LK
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

variable {r : Input} {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l r peers' d' code other}

theorem scan_request (same : ScanPublic c c') {pos trial prior trial' prior'}
    (mem : (.request pos trial prior) ∈ route i)
    (mem' : (.request pos trial' prior') ∈ route r)
    (kind : trial.kind = trial'.kind) (count : trial.count = trial'.count)
    (dist : trial.distances = trial'.distances) (pick : trial.allocated = trial'.allocated)
      (h : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
      (first : RequestStart.vacant l (byteView u.mem) = trial.allocated.map Fin.val)
      (current : Current l (byteView u.mem) (feed l i peers (byteView initial.mem) d prior))
      (h' : Handoff l code s' u' (childPC other.rip .request_start) (sitePC other.rip 51))
      (first' : RequestStart.vacant l (byteView u'.mem) = trial'.allocated.map Fin.val)
      (current' : Current l (byteView u'.mem) (feed l r peers' (byteView other.mem) d' prior'))
    {ys ys' : List RequestStart.X86_64.Event}
    (en : RequestStart.X86_64.Boundary auth (c.request pos trial prior u)) (en' : RequestStart.X86_64.Boundary auth (c'.request pos trial' prior' u'))
    (run : RequestStart.X86_64.Execution (c.request pos trial prior u) ys t) (run' : RequestStart.X86_64.Execution (c'.request pos trial' prior' u') ys' t') :
    ys = ys' ∧ RequestStart.Releases l (loan l code)
      (deliveries l i peers (byteView initial.mem) d pos trial prior)
      (deliveries l r peers' (byteView other.mem) d' pos trial' prior') (byteView u.mem) (byteView u'.mem) (byteView t.mem) (byteView t'.mem) := by
  have args : requestArgs l i pos trial = requestArgs l r pos trial' := by
    rw [requestArgs,requestArgs,same.keys.slot,kind,count,dist]
  have original := first'
  rw [← pick] at first'
  have inputs := same.choices _ _ _ mem _ _ mem' kind count dist pick
  have transfer (arg : RequestStart.Args) (eq : requestArgs l i pos trial = arg)
      (right : RequestStart.X86_64.Driver l (recipient l r peers' (byteView other.mem) d' prior' pos) arg (loan l code) u')
      (ready : RequestStart.X86_64.Boundary auth right) (done : RequestStart.X86_64.Execution right ys' t')
      (binds : ∀ j, trial.allocated = some j → ((c.request pos trial prior u) j).bind = (right j).bind) :
      ys = ys' ∧ RequestStart.Releases l (loan l code)
        (RequestStart.deliveries l (byteView u.mem) (requestArgs l i pos trial) (recipient l i peers (byteView initial.mem) d prior pos))
        (RequestStart.deliveries l (byteView u'.mem) arg (recipient l r peers' (byteView other.mem) d' prior' pos))
        (byteView u.mem) (byteView u'.mem) (byteView t.mem) (byteView t'.mem) := by
    subst arg
    have pub : RequestStart.X86_64.Comparable (c.request pos trial prior u) right := by
      refine ⟨(h.pc.trans ((congrArg (fun z => childPC z .request_start) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),first.trans first'.symm,?_,?_⟩
      · intro j hit
        have chosen := selected_slot first (.inl hit)
        have seq := (inputs j chosen).1
        simp only [RequestStart.message,RequestStart.Args.message,current.2,current'.2,seq,and_self]
      · intro j hit
        have chosen := selected_slot first (.inr hit)
        refine ⟨?_,binds j chosen⟩
        rw [planned_packet current,args,planned_packet current']
        exact (inputs j chosen).2.1
    exact ⟨X86_64.discv5_request_start.equal.publicTrace
          l _ _ _ (loan l code) u u' auth auth (c.request pos trial prior u) right en ready pub _ _ _ _ run done,
      X86_64.discv5_request_start.equal.disclosure
          l _ _ _ (loan l code) u u' auth auth (c.request pos trial prior u) right en ready pub _ _ _ _ run done⟩
  have out := transfer _ args (c'.request pos trial' prior' u') en' run' (fun j hit => (inputs j hit).2.2 u u')
  rw [call_order first current,call_order original current'] at out
  exact out

end Discv5.LookupAdvance.X86_64
