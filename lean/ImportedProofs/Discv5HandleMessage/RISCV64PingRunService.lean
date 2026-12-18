import ImportedProofs.Discv5HandleMessage.RISCV64PingGateEntry
import ImportedProofs.Discv5HandleMessage.RISCV64Service

noncomputable section
namespace Discv5.OnPing.RISCV64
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
    (r : Request) (d : Table) (code : Address → Prop) (initial : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry base r d c initial
  run := Execution base c initial
  steps := Trace.steps
  bound := ∀ e v, Execution base c initial e v → Budget base r c initial e.steps
  result := fun e v =>
      match e.answer with
      | none => Table.status (ramView p initial) l d = 0#64 ∧ Reply.Stable l (ramView p initial) (ramView p v)
      | some _ => Table.status (ramView p initial) l d ≠ 0#64 ∧
        SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
        (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected base r d c initial v e
  isolated := fun e v =>
      RaceFree base r d c initial v e
  effects := fun e v =>
      match e.answer with
      | none => Reply.Stable l (ramView p initial) (ramView p v)
      | some a => SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
        ∃ y u w k m z, Route base r c initial y a u w k m z ∧
          ∃ u' y', Reply.RISCV64.Path (childPC base .reply) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) a.send u' y' z ∧
          SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) i) a.send.send

theorem dispatch_certified (p : Placement) (base : Address) (l : Layout) (i : Input)
    (r : Request) (d : Table) (code : Address → Prop) (initial : Machine)
    (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) :
    Certified p code initial (dispatchService p base l i r d code initial c) := by
  have proof := HandleMessage.RISCV64.links.ping
  constructor
  · exact proof.termination p base l i r d code c initial
  intro ready e v path
  have abi := proof.abi p base l i r d code c initial ready e v path
  have free := proof.concurrency p base l i r d code c initial ready e v path
  exact ⟨proof.reference p base l i r d code c initial ready e v path,
    proof.memorySafety.2 p base l i r d code c initial ready e v path,
    free,proof.effects p base l i r d code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnPing.RISCV64
