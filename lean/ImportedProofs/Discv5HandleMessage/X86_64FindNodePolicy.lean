import ImportedProofs.Discv5HandleMessage.X86_64FindNodeRunService
import ImportedProofs.Discv5HandleMessage.X86_64Policy

noncomputable section
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.X86_64 (Service Policy)

def dispatchPolicy (_auth : MsgFinish.X86_64.Authority) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Cpu)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    Policy (List Event) where
  common := ∃ eq : j = i, Comparable c (show Driver l i d' code other from eq ▸ c')
  aligned := fun e f => e = f
  released := fun _ _ v w =>
    Releases l i d d' (byteView initial.mem) (byteView other.mem)
      (byteView v.mem) (byteView w.mem)
  timed := fun e f => ∀ cost : (List Event) → Nat, cost e = cost f

theorem policy_checked (auth : MsgFinish.X86_64.Authority) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Cpu)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    (dispatchPolicy auth l i j d d' code initial other c c').Checked
      (dispatchService auth l i d code initial c)
      (dispatchService auth l j d' code other c') := by
  intro left right shared e f v w a b
  obtain ⟨eq,same⟩ := shared
  subst j
  have proof := HandleMessage.X86_64.links.findNode
  exact ⟨proof.publicTrace l i d d' code initial other auth auth c c' left right same e f v w a b,
    proof.disclosure l i d d' code initial other auth auth c c' left right same e f v w a b,
    proof.timing l i d d' code initial other auth auth c c' left right same e f v w a b⟩

end Discv5.OnFindNode.X86_64
