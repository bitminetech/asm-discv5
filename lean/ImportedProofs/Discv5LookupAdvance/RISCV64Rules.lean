import ImportedProofs.Discv5LookupAdvance.RISCV64ReqRule
import ImportedProofs.Discv5LookupAdvance.RISCV64EmitRule
import ImportedProofs.Discv5LookupAdvance.RISCV64DistRule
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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

structure Entry (c : Driver p base l i peers d code initial) : Prop where
  origin : Start p base l i peers d code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  index_grant : ∀ s, Reached c (.body .index) s →
    Inv p base l i peers d code initial .active s →
    WordRead p (put s .nextPC (fallPC base 18)) (l.scratch.base+8#64)
  count_grant : ∀ (j : Fin 16) (acc : Nat) (cand : Candidate) s, Reached c (.body (.count j.val (asked cand))) s →
    Inv p base l i peers d code initial (.count j.val acc) s →
    i.candidates[j.val]? = some cand →
    WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)
  count_read : ∀ (j : Fin 16) (acc : Nat) (cand : Candidate) s, Reached c (.body (.count j.val (asked cand))) s →
    Inv p base l i peers d code initial (.count j.val acc) s →
    i.candidates[j.val]? = some cand →
    WordRead p (put (probeAt base l i j s) .nextPC (fallPC base 33)) ((candidateArea l i.lookup j).base+104)
  restart_grant : ∀ s, Reached c (.body .restart) s →
    Inv p base l i peers d code initial (.count i.candidates.length i.pending) s →
    WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)
  skip_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val false)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = false →
    WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)
  skip_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val false)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = false →
    WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)
  limit_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)
  limit_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)
  select_grant : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)
  select_read : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.inspect j.val true)) s →
    Inv p base l i peers d code initial (.query j.val progress) s →
    i.candidates[j.val]? = some cand →
    eligible cand = true →
    WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)
  settle_access : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.body (.result j.val (!progress.free.isEmpty))) s →
    Inv p base l i peers d code initial (.result j progress cand) s →
    progress.free.isEmpty = false →
      MarkAccess p base initial l i code j (request_startResultState base (returned l progress.free) s)
  running_grant : ∀ (progress : Progress) s, Reached c (.body .finish) s →
    Inv p base l i peers d code initial (.query i.candidates.length progress) s →
    WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)
  finished_grant : ∀ (progress : Progress) s, Reached c (.body .finish) s →
    Inv p base l i peers d code initial (.query i.candidates.length progress) s →
    WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)
  clear_grant : ∀ s, Reached c (.body .clear) s →
    Inv p base l i peers d code initial .clear s →
    OrdinaryWordWrite (put s .nextPC (fallPC base 71))
      ((lookupArea l i.lookup).base+32) (p.physical ((lookupArea l i.lookup).base+32))
  clear_aligned : ∀ s, Reached c (.body .clear) s →
    Inv p base l i peers d code initial .clear s →
    ((lookupArea l i.lookup).base+32).toNat % 8 = 0
  clear_map : ∀ s, Reached c (.body .clear) s →
    Inv p base l i peers d code initial .clear s →
    Mapped p l (loan l code) ((lookupArea l i.lookup).base+32) 8
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i peers d code initial .leave s →
    ExitPlatform p initial s base
  distance_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.distances j.val) s →
    Inv p base l i peers d code initial (.distance j progress cand) s →
    DistanceMapping p (lookup_distancesCall s base (lookupArea l i.lookup).base (candidateArea l i.lookup j).base) (childPC base .lookup_distances) code
  request_host : ∀ (j : Fin 16) (progress : Progress) (cand : Candidate) s, Reached c (.request j.val (attempt i cand progress.free.head?) progress.prior) s →
    Inv p base l i peers d code initial (.request j progress cand) s →
    RequestStart.RISCV64.LookupHost (base := (childPC base .request_start)) (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall s base l.scratch.base (candidateArea l i.lookup j).base))
  emit_grant : ∀ s, Reached c .done s →
    Inv p base l i peers d code initial .emit s →
    ∀ u, Kept s u → u.mem = s.mem →
      WordRead p (put u .nextPC (fallPC base 74)) ((lookupArea l i.lookup).base+40)
  emit_host : ∀ s, Reached c .done s →
    Inv p base l i peers d code initial .emit s →
    DoneMapping p (emit_doneCall s base l.scratch.base (lookupArea l i.lookup).base i.found) (childPC base .emit_done) code

variable {c : Driver p base l i peers d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv p base l i peers d code initial) := by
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
    exact clear_rule o w (h.guard _ _ before) (h.clear_grant _ before w) (h.clear_aligned _ before w) (h.clear_map _ before w)
  | leave =>
    exact leave_rule o w (h.leave_platform _ before w)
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
      Returned initial t ∧ Outcome l i peers d code (ramView p initial) (ramView p t) (reference i) ∧
      ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q :=
  h.rules.complete (program_path i h.origin.validInput) rfl

end Discv5.LookupAdvance.RISCV64
