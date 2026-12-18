import ImportedProofs.Discv5HandleMessage.ARM64FindNodeRunService
import ImportedProofs.Discv5HandleMessage.ARM64Policy

noncomputable section
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.ARM64 (Service Policy)

def dispatchPolicy (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : State)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    Policy (List Event) where
  common := ∃ eq : j = i, Comparable c (show Driver l i d' code other from eq ▸ c')
  aligned := fun e f => e = f
  released := fun _ _ v w =>
    Releases l i d d' initial.mem other.mem
      v.mem w.mem
  timed := fun e f => ∀ cost : (List Event) → Nat, cost e = cost f

theorem policy_checked (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : State)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    (dispatchPolicy l i j d d' code initial other c c').Checked
      (dispatchService l i d code initial c)
      (dispatchService l j d' code other c') := by
  intro left right shared e f v w a b
  obtain ⟨eq,same⟩ := shared
  subst j
  have proof := HandleMessage.ARM64.links.findNode
  exact ⟨proof.publicTrace l i d d' code initial other c c' left right same e f v w a b,
    proof.disclosure l i d d' code initial other c c' left right same e f v w a b,
    proof.timing l i d d' code initial other c c' left right same e f v w a b⟩

end Discv5.OnFindNode.ARM64
