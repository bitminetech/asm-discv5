import ImportedProofs.Discv5HandleMessage.ARM64TalkReqRunService
import ImportedProofs.Discv5HandleMessage.ARM64Policy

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

open HandleMessage.ARM64 (Service Policy)

def dispatchPolicy (l : Layout) (i k : Input)
    (_id : Id) (code : Address → Prop) (initial other : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) :
    Policy Trace where
  common := Comparable c c' initial other
  aligned := fun e f => e = f
  released := fun _ _ v w =>
    SendMessage.Disclosure l i k v.mem w.mem
  timed := fun e f => ∀ cost : Trace → Nat, cost e = cost f

theorem policy_checked (l : Layout) (i k : Input)
    (id : Id) (code : Address → Prop) (initial other : State)
    (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) :
    (dispatchPolicy l i k id code initial other c c').Checked
      (dispatchService l i id code initial c)
      (dispatchService l k id code other c') := by
  intro left right shared e f v w a b
  have same := shared
  have proof := HandleMessage.ARM64.links.talk
  exact ⟨proof.publicTrace l i k id code c c' initial other left right same e f v w a b,
    proof.disclosure l i k id code c c' initial other left right same e f v w a b,
    proof.timing l i k id code c c' initial other left right same e f v w a b⟩

end Discv5.OnTalkReq.ARM64
