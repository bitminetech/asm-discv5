import ImportedProofs.Discv5HandleMessage.RISCV64NodesRunService
import ImportedProofs.Discv5HandleMessage.RISCV64Policy

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage.RISCV64 (Service Policy)

def dispatchPolicy (p : Placement) (base : Address) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Machine)
    (c : Driver p base l i d code initial)
    (c' : Driver p base l j d' code other) :
    Policy (List Event) where
  common := ∃ eq : j = i, Comparable c (show Driver p base l i d' code other from eq ▸ c') ∧
    Calls c (show Driver p base l i d' code other from eq ▸ c')
  aligned := fun e f => Aligned (Paired l i p base) e f
  released := fun e f v w =>
    ∃ eq : j = i,
    Chain (Coupled (Audit c) (Audit (show Driver p base l i d' code other from eq ▸ c')) (Released c (show Driver p base l i d' code other from eq ▸ c'))) (route i)
      (initial,other) (e.zip f) (v,w)
  timed := fun e f => ∀ cost : Costs, ∃ n, Charges cost l i p base e f n n

theorem policy_checked (p : Placement) (base : Address) (l : Layout) (i j : Input)
    (d d' : SendMessage.Input) (code : Address → Prop) (initial other : Machine)
    (c : Driver p base l i d code initial)
    (c' : Driver p base l j d' code other) :
    (dispatchPolicy p base l i j d d' code initial other c c').Checked
      (dispatchService p base l i d code initial c)
      (dispatchService p base l j d' code other c') := by
  intro left right shared e f v w a b
  obtain ⟨eq,same,calls⟩ := shared
  subst j
  have proof := HandleMessage.RISCV64.links.nodes
  exact ⟨proof.publicTrace p base l i d d' code initial other c c' left right same calls e f v w a b,
    ⟨rfl,proof.disclosure p base l i d d' code initial other c c' left right same calls e f v w a b⟩,
    proof.timing p base l i d d' code initial other c c' left right same calls e f v w a b⟩

end Discv5.OnNodes.RISCV64
