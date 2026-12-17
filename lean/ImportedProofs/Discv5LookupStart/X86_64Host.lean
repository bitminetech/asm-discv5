import ImportedProofs.Discv5LookupStart.X86_64Post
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
/-- Platform and image grants used by the first advance. LookupStart
    establishes the arguments, stack, lookup contents and queue state. -/
structure SeedHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i peers d code initial) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q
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

theorem SeedHost.boundary {auth : MsgFinish.X86_64.Authority} {c : Driver l i peers d code initial}
    (host : SeedHost auth c) (origin : Start l i peers d code initial) :
    Boundary auth c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    distance_host := host.distance_host
    request_host := host.request_host
    emit_host := host.emit_host },host.fetch,host.data⟩

end Discv5.LookupAdvance.X86_64
