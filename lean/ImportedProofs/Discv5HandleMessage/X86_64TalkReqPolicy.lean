import ImportedProofs.Discv5HandleMessage.X86_64TalkReqRunService
import ImportedProofs.Discv5HandleMessage.X86_64Policy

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

open HandleMessage.X86_64 (Service Policy)

def dispatchPolicy (_auth : MsgFinish.X86_64.Authority) (l : Layout) (i k : Input)
    (_id : Id) (code : Address → Prop) (initial other : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) :
    Policy Trace where
  common := Comparable c c' initial other
  aligned := fun e f => e = f
  released := fun _ _ v w =>
    SendMessage.Disclosure l i k (byteView v.mem) (byteView w.mem)
  timed := fun e f => ∀ cost : Trace → Nat, cost e = cost f

theorem policy_checked (auth : MsgFinish.X86_64.Authority) (l : Layout) (i k : Input)
    (id : Id) (code : Address → Prop) (initial other : Cpu)
    (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) :
    (dispatchPolicy auth l i k id code initial other c c').Checked
      (dispatchService auth l i id code initial c)
      (dispatchService auth l k id code other c') := by
  intro left right shared e f v w a b
  have same := shared
  have proof := HandleMessage.X86_64.links.talk
  exact ⟨proof.publicTrace auth auth l i k id code c c' initial other left right same e f v w a b,
    proof.disclosure auth auth l i k id code c c' initial other left right same e f v w a b,
    proof.timing auth auth l i k id code c c' initial other left right same e f v w a b⟩

end Discv5.OnTalkReq.X86_64
