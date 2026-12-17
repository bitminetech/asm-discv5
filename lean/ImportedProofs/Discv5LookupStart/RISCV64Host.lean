import ImportedProofs.Discv5LookupStart.RISCV64Post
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

open Discv5.Bucket.RISCV64 (Stable)

/-- Platform and image grants used by the first advance. LookupStart
    establishes the arguments, stack, lookup contents and queue state. -/
structure SeedHost (c : Driver p base l i peers d code initial) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  integerM : ∀ t, Stable p initial t → (currentlyEnabled .Ext_M).run t = .ok true t
  optionalM : ∀ t, Stable p initial t → ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  image : ∀ q, (callerCode base).Contains q → code q
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l i) .nextPC (fallPC base 16)) ((lookupArea l i.lookup).base+32#64)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q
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

theorem SeedHost.boundary {c : Driver p base l i peers d code initial}
    (host : SeedHost c) (origin : Start p base l i peers d code initial) :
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
    clear_aligned := host.clear_aligned
    clear_map := host.clear_map
    leave_platform := host.leave_platform
    distance_host := host.distance_host
    request_host := host.request_host
    emit_grant := host.emit_grant
    emit_host := host.emit_host },host.fetch,host.data⟩

end Discv5.LookupAdvance.RISCV64
