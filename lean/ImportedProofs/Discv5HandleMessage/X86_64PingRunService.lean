import ImportedProofs.Discv5HandleMessage.X86_64PingGateEntry
import ImportedProofs.Discv5HandleMessage.X86_64Service

noncomputable section
namespace Discv5.OnPing.X86_64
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
    (r : Request) (d : Table) (code : Address → Prop) (initial : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) :
    Service Trace where
  entry := Entry auth r d c initial
  run := Execution c initial
  steps := Trace.steps
  bound := ∀ e v, Execution c initial e v → Budget r c initial e.steps
  result := fun e v =>
      match e.answer with
      | none => Table.status (byteView initial.mem) l d = 0#64 ∧ Reply.Stable l (byteView initial.mem) (byteView v.mem)
      | some _ => Table.status (byteView initial.mem) l d ≠ 0#64 ∧
        SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
        (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  safe := fun e v =>
      Protected auth r d c initial v e
  isolated := fun e v =>
      RaceFree auth r d c initial v e
  effects := fun e v =>
      match e.answer with
      | none => Reply.Stable l (byteView initial.mem) (byteView v.mem)
      | some a => SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
        ∃ y u w k m z, Route auth r c initial y a u w k m z ∧
          ∃ u' y', Reply.X86_64.Path c (replyCall initial.rip m) a.send u' y' z ∧
          SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') (SendMessage.X86_64.labels (Reply.X86_64.sendCall (replyCall initial.rip m).rip u').rip l (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') i) a.send.send

theorem dispatch_certified (auth : MsgFinish.X86_64.Authority) (l : Layout) (i : Input)
    (r : Request) (d : Table) (code : Address → Prop) (initial : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) :
    Certified code initial (dispatchService auth l i r d code initial c) := by
  have proof := HandleMessage.X86_64.links.ping
  constructor
  · exact proof.termination auth l i r d code c initial
  intro ready e v path
  have abi := proof.abi auth l i r d code c initial ready e v path
  have free := proof.concurrency auth l i r d code c initial ready e v path
  exact ⟨proof.reference auth l i r d code c initial ready e v path,
    proof.memorySafety.2 auth l i r d code c initial ready e v path,
    free,proof.effects auth l i r d code c initial ready e v path,
    ⟨abi.pc,abi.sp,abi.running,abi.saved,abi.fixed⟩,free.text⟩

end Discv5.OnPing.X86_64
