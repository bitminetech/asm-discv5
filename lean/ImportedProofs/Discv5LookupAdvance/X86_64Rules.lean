import ImportedProofs.Discv5LookupAdvance.X86_64ReqRule
import ImportedProofs.Discv5LookupAdvance.X86_64EmitRule
import ImportedProofs.Discv5LookupAdvance.X86_64DistRule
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
structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i peers d code initial) : Prop where
  origin : Start l i peers d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  distance_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.distances j.val) s →
    Inv l i peers d code initial (.distance j progress cand) s →
    DistanceMapping (distanceGrant auth) (lookup_distancesCall initial.rip s) code
  request_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.request j.val (attempt i cand progress.free.head?) progress.prior) s →
    Inv l i peers d code initial (.request j progress cand) s →
    RequestStart.X86_64.LookupHost auth (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall initial.rip s))
  emit_host : ∀ s, Reached c .done s →
    Inv l i peers d code initial .emit s →
    DoneMapping (doneGrant auth) (emit_doneCall initial.rip i.found s) code

variable {c : Driver l i peers d code initial}

theorem Entry.rules (h : Entry auth c) :
    Rules (Step c) (Audit auth c) (Edge i) (route i) initial (Inv l i peers d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | idle hflag =>
    change s = initial at w
    subst s
    exact idle_rule o hflag
  | enter hflag =>
    change s = initial at w
    subst s
    exact enter_rule o hflag
  | index =>
    exact index_rule o w (h.guard _ _ before)
  | count j acc cand here _ =>
    exact count_rule o w (h.guard _ _ before) here
  | restart =>
    exact restart_rule o w (h.guard _ _ before)
  | skip j progress cand here fresh =>
    exact skip_rule o w (h.guard _ _ before) here fresh
  | limit j progress cand here fresh cap fit =>
    exact limit_rule o w (h.guard _ _ before) here fresh cap fit
  | select j progress cand here fresh cap =>
    exact select_rule o w (h.guard _ _ before) here fresh cap
  | defer j progress =>
    exact hold_rule o w (h.guard _ _ before)
  | advance j progress =>
    exact forward_rule o w (h.guard _ _ before)
  | prepare j progress cand =>
    exact pack_rule o w (h.guard _ _ before)
  | result j progress cand =>
    exact settle_rule o w (h.guard _ _ before)
  | running progress onFlag fit waits live order =>
    exact running_rule o w (h.guard _ _ before) onFlag fit waits live order
  | finished progress onFlag empty retire quiet =>
    exact finished_rule o w (h.guard _ _ before) onFlag empty retire quiet
  | clear =>
    exact clear_rule o w (h.guard _ _ before)
  | leave =>
    exact leave_rule o w (h.guard _ _ before)
  | distance j progress cand =>
    exact distance_rule o w (h.guard _ _ before) (h.distance_host j progress cand _ before w)
  | request j progress cand =>
    exact request_rule o w (h.guard _ _ before) (h.request_host j progress cand _ before w)
  | emit =>
    exact emit_rule o w (h.guard _ _ before) (h.emit_host _ before w)

theorem Entry.complete (h : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i peers d code (byteView initial.mem) (byteView t.mem) (reference i) ∧
      ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q :=
  h.rules.complete (program_path i h.origin.validInput) rfl

end Discv5.LookupAdvance.X86_64
