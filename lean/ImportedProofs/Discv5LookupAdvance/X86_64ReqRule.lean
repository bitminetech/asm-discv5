import ImportedProofs.Discv5LookupAdvance.X86_64Ending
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

theorem request_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.request j progress cand) s) (guard : Guard initial s)
    (host : RequestStart.X86_64.LookupHost auth (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall initial.rip s))) :
    Total (Step c) (Audit auth c) (.request j.val (attempt i cand progress.free.head?) progress.prior) s
      (Inv l i peers d code initial (.result j progress cand)) := by
  obtain ⟨parent,packed,here,fresh,prior⟩ := w
  have path := request_approach o parent guard
  obtain ⟨call,regs⟩ := request_handoff o parent packed
  have data := prior.keep call.setup
  have params : requestArgs l i j.val (attempt i cand progress.free.head?) = parameters l i j cand :=
    request_args (p := progress)
  have io : recipient l i peers (byteView initial.mem) d progress.prior j.val =
      selectedInput l i peers (byteView initial.mem) d progress j := by rw [recipient,slot_val]; rfl
  have entry := request_entry o parent call regs params io here data host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.request path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | request alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.request call data.state.room.head data.index entry child,
      request_post o parent call params io here fresh data entry child⟩

end Discv5.LookupAdvance.X86_64
