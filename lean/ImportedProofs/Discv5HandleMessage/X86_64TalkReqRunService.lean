import ImportedProofs.Discv5HandleMessage.X86_64TalkReqGateEntry
import ImportedProofs.Discv5HandleMessage.X86_64Service

noncomputable section
namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.X86_64 (Service Certified)

def dispatchService (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry auth id c initial
  run := Execution c initial
  steps := Trace.steps
  bound := ∃ t xs w ws, ReqidOut.X86_64.Completed (first initial) t xs ∧ MsgFinish.X86_64.Completed (Reply.X86_64.first (second initial.rip t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 104 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (second initial.rip t).rip w))
  result := fun _ v =>
      SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
      (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected auth id c initial v e
  isolated := fun e v =>
      RaceFree auth id c initial v e
  effects := fun e v =>
      SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
        ∃ t z, Path auth id c initial e t z v ∧
          ∃ u y, Reply.X86_64.Path c (second initial.rip t) e.send u y z ∧
          SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (second initial.rip t).rip u) (SendMessage.X86_64.labels (Reply.X86_64.sendCall (second initial.rip t).rip u).rip l (Reply.X86_64.sendCall (second initial.rip t).rip u) i) e.send.send

theorem dispatch_certified (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) :
    Certified code initial (dispatchService auth l i id code initial c) := by
  have proof := HandleMessage.X86_64.links.talk
  constructor
  · exact proof.termination auth l i id code c initial
  intro ready e v path
  have abi := proof.abi auth l i id code c initial ready e v path
  have free := proof.concurrency auth l i id code c initial ready e v path
  exact ⟨proof.reference auth l i id code c initial ready e v path,
    proof.memorySafety.2 auth l i id code c initial ready e v path,
    free,proof.effects auth l i id code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnTalkReq.X86_64
