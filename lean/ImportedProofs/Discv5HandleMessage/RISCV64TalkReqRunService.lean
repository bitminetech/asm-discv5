import ImportedProofs.Discv5HandleMessage.RISCV64TalkReqGateEntry
import ImportedProofs.Discv5HandleMessage.RISCV64Service

noncomputable section
namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.RISCV64 (Service Certified)

def dispatchService (p : Placement) (base : Address) (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry base id c initial
  run := Execution base c initial
  steps := Trace.steps
  bound := ∃ t xs w ws, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs ∧ MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (second p base l id t) l) w ws ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 37 + 171 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base))
  result := fun _ v =>
      SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
      (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected base id c initial v e
  isolated := fun e v =>
      RaceFree base id c initial v e
  effects := fun e v =>
      SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
        ∃ t z, Path base id c initial e t z v ∧
          ∃ u y, Reply.RISCV64.Path (childPC base .reply) c (second p base l id t) e.send u y z ∧
          SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u (childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u (childPC base .reply) l.scratch.base) i) e.send.send

theorem dispatch_certified (p : Placement) (base : Address) (l : Layout) (i : Input)
    (id : Id) (code : Address → Prop) (initial : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) :
    Certified p code initial (dispatchService p base l i id code initial c) := by
  have proof := HandleMessage.RISCV64.links.talk
  constructor
  · exact proof.termination p base l i id code c initial
  intro ready e v path
  have abi := proof.abi p base l i id code c initial ready e v path
  have free := proof.concurrency p base l i id code c initial ready e v path
  exact ⟨proof.reference p base l i id code c initial ready e v path,
    proof.memorySafety.2 p base l i id code c initial ready e v path,
    free,proof.effects p base l i id code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnTalkReq.RISCV64
