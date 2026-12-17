import ImportedProofs.Discv5LookupAdvance.ARM64ReqRule
import ImportedProofs.Discv5LookupAdvance.ARM64EmitRule
import ImportedProofs.Discv5LookupAdvance.ARM64DistRule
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

structure Entry (c : Driver l i peers d code initial) : Prop where
  origin : Start l i peers d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  index_grant : ∀ s, Reached c (.body .index) s →
    Inv l i peers d code initial .active s →
    s.mem.canRead (l.scratch.base+8#64) 8 = true
  count_grant : ∀ (j : Fin 16) (acc : Nat) (cand : Candidate) s, Reached c (.body (.count j.val (asked cand))) s →
    Inv l i peers d code initial (.count j.val acc) s →
    i.candidates[j.val]? = some cand →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  count_read : ∀ (j : Fin 16) (acc : Nat) (cand : Candidate) s, Reached c (.body (.count j.val (asked cand))) s →
    Inv l i peers d code initial (.count j.val acc) s →
    i.candidates[j.val]? = some cand →
    (probeAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true
  restart_grant : ∀ s, Reached c (.body .restart) s →
    Inv l i peers d code initial (.count i.candidates.length i.pending) s →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  skip_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val false)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = false →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  skip_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val false)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = false →
    (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true
  limit_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  limit_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true
  select_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  select_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true
  settle_access : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.result j.val (!progress.free.isEmpty))) s →
    Inv l i peers d code initial (.result j progress cand) s →
    progress.free.isEmpty = false →
      MarkAccess initial l i j (request_startResultState initial.pc (returned l progress.free) s)
  running_grant : ∀ (progress : Progress) s, Reached c (.body .finish) s →
    Inv l i peers d code initial (.query i.candidates.length progress) s →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  finished_grant : ∀ (progress : Progress) s, Reached c (.body .finish) s →
    Inv l i peers d code initial (.query i.candidates.length progress) s →
    s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true
  clear_grant : ∀ s, Reached c (.body .clear) s →
    Inv l i peers d code initial .clear s →
    s.mem.canWrite ((lookupArea l i.lookup).base+32) 8 = true
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i peers d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  distance_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.distances j.val) s →
    Inv l i peers d code initial (.distance j progress cand) s →
    DistanceMapping (lookup_distancesCall initial.pc s) code
  request_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.request j.val (attempt i cand progress.free.head?) progress.prior) s →
    Inv l i peers d code initial (.request j progress cand) s →
    RequestStart.ARM64.LookupHost (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall initial.pc s))
  emit_grant : ∀ s, Reached c .done s →
    Inv l i peers d code initial .emit s →
    s.mem.canRead ((lookupArea l i.lookup).base+40) 8 = true
  emit_host : ∀ s, Reached c .done s →
    Inv l i peers d code initial .emit s →
    DoneMapping i.capacity (emit_doneCall initial.pc i.found s) code

variable {c : Driver l i peers d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv l i peers d code initial) := by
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
    exact index_rule o w (h.guard _ _ before) (h.index_grant _ before w)
  | count j acc cand here _ =>
    exact count_rule o w (h.guard _ _ before) here (h.count_grant j acc cand _ before w here) (h.count_read j acc cand _ before w here)
  | restart =>
    exact restart_rule o w (h.guard _ _ before) (h.restart_grant _ before w)
  | skip j progress cand here fresh =>
    exact skip_rule o w (h.guard _ _ before) here fresh (h.skip_grant j progress cand _ before w here fresh) (h.skip_read j progress cand _ before w here fresh)
  | limit j progress cand here fresh cap fit =>
    exact limit_rule o w (h.guard _ _ before) here fresh cap fit (h.limit_grant j progress cand _ before w here fresh) (h.limit_read j progress cand _ before w here fresh)
  | select j progress cand here fresh cap =>
    exact select_rule o w (h.guard _ _ before) here fresh cap (h.select_grant j progress cand _ before w here fresh) (h.select_read j progress cand _ before w here fresh)
  | defer j progress =>
    exact hold_rule o w (h.guard _ _ before)
  | advance j progress =>
    exact forward_rule o w (h.guard _ _ before)
  | prepare j progress cand =>
    exact pack_rule o w (h.guard _ _ before)
  | result j progress cand =>
    exact settle_rule o w (h.guard _ _ before) (h.settle_access j progress cand _ before w)
  | running progress onFlag fit waits live order =>
    exact running_rule o w (h.guard _ _ before) (h.running_grant progress _ before w) onFlag fit waits live order
  | finished progress onFlag empty retire quiet =>
    exact finished_rule o w (h.guard _ _ before) (h.finished_grant progress _ before w) onFlag empty retire quiet
  | clear =>
    exact clear_rule o w (h.guard _ _ before) (h.clear_grant _ before w)
  | leave =>
    exact leave_rule o w (h.guard _ _ before) (h.leave_read _ before w)
  | distance j progress cand =>
    exact distance_rule o w (h.guard _ _ before) (h.distance_host j progress cand _ before w)
  | request j progress cand =>
    exact request_rule o w (h.guard _ _ before) (h.request_host j progress cand _ before w)
  | emit =>
    exact emit_rule o w (h.guard _ _ before) (h.emit_grant _ before w) (h.emit_host _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l i peers d code initial.mem t.mem (reference i) ∧
      ∀ q, code q → t.mem.read8 q = initial.mem.read8 q :=
  h.rules.complete (program_path i h.origin.validInput) rfl

end Discv5.LookupAdvance.ARM64
