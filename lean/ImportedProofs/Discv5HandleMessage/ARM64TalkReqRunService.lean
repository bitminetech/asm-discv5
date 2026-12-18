import ImportedProofs.Discv5HandleMessage.ARM64TalkReqGateEntry
import ImportedProofs.Discv5HandleMessage.ARM64Service

noncomputable section
namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.ARM64 (Service Certified)

def dispatchService (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry id c initial
  run := Execution c initial
  steps := Trace.steps
  bound := ∃ t xs w ws, ReqidOut.ARM64.Completed (first initial) t xs ∧ MsgFinish.ARM64.Completed (Reply.ARM64.first (second initial.pc t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 111 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (second initial.pc t).pc w))
  result := fun _ v =>
      SendMessage.Functional l i initial.mem v.mem ∧
      (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected id c initial v e
  isolated := fun e v =>
      RaceFree id c initial v e
  effects := fun e v =>
      SendMessage.Accounted l i initial.mem v.mem ∧
        ∃ t z, Path id c initial e t z v ∧
          ∃ u y, Reply.ARM64.Path c (second initial.pc t) e.send u y z ∧
          SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (second initial.pc t).pc u) (SendMessage.ARM64.labels (Reply.ARM64.sendCall (second initial.pc t).pc u).pc l (Reply.ARM64.sendCall (second initial.pc t).pc u) i) e.send.send

theorem dispatch_certified (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) :
    Certified code initial (dispatchService l i id code initial c) := by
  have proof := HandleMessage.ARM64.links.talk
  constructor
  · exact proof.termination l i id code c initial
  intro ready e v path
  have abi := proof.abi l i id code c initial ready e v path
  have free := proof.concurrency l i id code c initial ready e v path
  exact ⟨proof.reference l i id code c initial ready e v path,
    proof.memorySafety.2 l i id code c initial ready e v path,
    free,proof.effects l i id code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnTalkReq.ARM64
