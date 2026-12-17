import ImportedProofs.Discv5LookupStart.ARM64Post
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

/-- Platform and image grants used by the first advance. LookupStart
    establishes the arguments, stack, lookup contents and queue state. -/
structure SeedHost (c : Driver l i peers d code initial) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  read : (first initial).mem.canRead ((lookupArea l i.lookup).base+32#64) 8 = true
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q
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

theorem SeedHost.boundary {c : Driver l i peers d code initial}
    (host : SeedHost c) (origin : Start l i peers d code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    index_grant := host.index_grant
    count_grant := host.count_grant
    count_read := host.count_read
    restart_grant := host.restart_grant
    skip_grant := host.skip_grant
    skip_read := host.skip_read
    limit_grant := host.limit_grant
    limit_read := host.limit_read
    select_grant := host.select_grant
    select_read := host.select_read
    settle_access := host.settle_access
    running_grant := host.running_grant
    finished_grant := host.finished_grant
    clear_grant := host.clear_grant
    leave_read := host.leave_read
    distance_host := host.distance_host
    request_host := host.request_host
    emit_grant := host.emit_grant
    emit_host := host.emit_host },host.fetch,host.data⟩

end Discv5.LookupAdvance.ARM64
