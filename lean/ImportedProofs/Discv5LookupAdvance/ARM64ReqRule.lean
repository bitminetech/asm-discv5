import ImportedProofs.Discv5LookupAdvance.ARM64Ending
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

variable {c : Driver l i peers d code initial}

theorem request_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.request j progress cand) s) (guard : Guard initial s)
    (host : RequestStart.ARM64.LookupHost (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall initial.pc s))) :
    Total (Step c) (Audit c) (.request j.val (attempt i cand progress.free.head?) progress.prior) s
      (Inv l i peers d code initial (.result j progress cand)) := by
  obtain ⟨parent,packed,here,fresh,prior⟩ := w
  have path := request_approach o parent guard
  obtain ⟨call,regs⟩ := request_handoff o parent packed
  have data := prior.keep call.setup
  have params : requestArgs l i j.val (attempt i cand progress.free.head?) = parameters l i j cand :=
    request_args (p := progress)
  have io : recipient l i peers initial.mem d progress.prior j.val =
      selectedInput l i peers initial.mem d progress j := by rw [recipient,slot_val]; rfl
  have entry := request_entry o call regs params io here data host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.request path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | request alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.request call data.state.room.head data.index entry child,
      request_post o parent call params io here fresh data entry child⟩

end Discv5.LookupAdvance.ARM64
