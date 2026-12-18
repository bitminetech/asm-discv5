import ImportedProofs.Discv5HandleMessage.ARM64PingGateEntry
import ImportedProofs.Discv5HandleMessage.ARM64Service

noncomputable section
namespace Discv5.OnPing.ARM64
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
    (r : Request) (d : Table) (code : Address → Prop) (initial : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry r d c initial
  run := Execution c initial
  steps := Trace.steps
  bound := ∀ e v, Execution c initial e v → Budget r c initial e.steps
  result := fun e v =>
      match e.answer with
      | none => Table.status initial.mem l d = 0#64 ∧ Reply.Stable l initial.mem v.mem
      | some _ => Table.status initial.mem l d ≠ 0#64 ∧
        SendMessage.Functional l i initial.mem v.mem ∧
        (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected r d c initial v e
  isolated := fun e v =>
      RaceFree r d c initial v e
  effects := fun e v =>
      match e.answer with
      | none => Reply.Stable l initial.mem v.mem
      | some a => SendMessage.Accounted l i initial.mem v.mem ∧
        ∃ y u w k m z, Route r c initial y a u w k m z ∧
          ∃ u' y', Reply.ARM64.Path c (replyCall initial.pc m) a.send u' y' z ∧
          SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') (SendMessage.ARM64.labels (Reply.ARM64.sendCall (replyCall initial.pc m).pc u').pc l (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') i) a.send.send

theorem dispatch_certified (l : Layout) (i : Input)
    (r : Request) (d : Table) (code : Address → Prop) (initial : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) :
    Certified code initial (dispatchService l i r d code initial c) := by
  have proof := HandleMessage.ARM64.links.ping
  constructor
  · exact proof.termination l i r d code c initial
  intro ready e v path
  have abi := proof.abi l i r d code c initial ready e v path
  have free := proof.concurrency l i r d code c initial ready e v path
  exact ⟨proof.reference l i r d code c initial ready e v path,
    proof.memorySafety.2 l i r d code c initial ready e v path,
    free,proof.effects l i r d code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnPing.ARM64
