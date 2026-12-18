import ImportedProofs.Discv5HandleMessage.X86_64NodesRunService
import ImportedProofs.Discv5HandleMessage.X86_64Policy

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open Bucket.X86_64 (read_write_word)
open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.X86_64 (Service Policy)

def dispatchPolicy (auth : MsgFinish.X86_64.Authority) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Cpu)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    Policy (List Event) where
  common := ∃ eq : j = i, Comparable c (show Driver l i d' code other from eq ▸ c') ∧
    Calls c (show Driver l i d' code other from eq ▸ c')
  aligned := fun e f => Aligned (Paired l i) e f
  released := fun e f v w =>
    ∃ eq : j = i,
    Chain (Coupled (Audit auth c) (Audit auth (show Driver l i d' code other from eq ▸ c')) (Released c (show Driver l i d' code other from eq ▸ c'))) (route i)
      (initial,other) (e.zip f) (v,w)
  timed := fun e f => ∀ cost : Costs, ∃ n, Charges cost l i e f n n

theorem policy_checked (auth : MsgFinish.X86_64.Authority) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Cpu)
    (c : Driver l i d code initial)
    (c' : Driver l j d' code other) :
    (dispatchPolicy auth l i j d d' code initial other c c').Checked
      (dispatchService auth l i d code initial c)
      (dispatchService auth l j d' code other c') := by
  intro left right shared e f v w a b
  obtain ⟨eq,same,calls⟩ := shared
  subst j
  have proof := HandleMessage.X86_64.links.nodes
  exact ⟨proof.publicTrace l i d d' code initial other auth c c' left right same calls e f v w a b,
    ⟨rfl,proof.disclosure l i d d' code initial other auth c c' left right same calls e f v w a b⟩,
    proof.timing l i d d' code initial other auth c c' left right same calls e f v w a b⟩

end Discv5.OnNodes.X86_64
