import ImportedProofs.Discv5NodesRecord.Footprint
import ImportedProofs.Discv5OnAddNode.Interface
import Proofs.Discv5NodesRecordEmitLoan
import Proofs.Discv5NodesRecordReturn

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader Covers)

def Layout.returnSlot (l : Layout) : Region := ⟨l.sp,l.target.linkBytes⟩

def Owned (l : Layout) (a : Address) := DataByte l a ∨ l.stack.Contains a
def Borrowed (l : Layout) (a : Address) := Owned l a ∨ l.returnSlot.Contains a

structure Headers (l : Layout) (m : Reader) : Prop where
  fits : l.workspace.size < 2^64
  size : m.word l.workspace.base = BitVec.ofNat 64 l.workspace.size
  queue : QueueReady l m

structure AccessRights (l : Layout) (read write : Address → Prop) : Prop where
  readLoan : ∀ a, Borrowed l a → read a
  writeLoan : ∀ a, Owned l a → write a

structure Compatible (l : Layout) (peerRead peerWrite : Address → Prop) : Prop where
  reads : ∀ a, peerRead a → ¬Owned l a
  writes : ∀ a, peerWrite a → ¬Borrowed l a

variable {l : Layout} {a : Address} {x : Address × Nat}

theorem WrapperWrite.owned (h : WrapperWrite l x) (v : l.Valid) : Covers (Owned l) x := by
  intro i hi
  rcases h with stack | work | ⟨idx,slot,counter⟩
  · exact .inr (stack i hi)
  · exact .inl (.inl (work i hi))
  · exact .inl (.inr (.inl (found_state v slot _ (counter i hi))))

theorem WrapperRead.borrowed (h : WrapperRead l x) (v : l.Valid) : Covers (Borrowed l) x := by
  intro i hi
  rcases h with privateLoan | request | ⟨target,link⟩
  · exact .inl (privateLoan.owned v i hi)
  · exact .inl (.inl (.inr (.inl ((Layout.request_bounds v).1.2 _ (request i hi)))))
  · exact .inr (by rw [Layout.returnSlot,target]; exact link i hi)

theorem not_owned (v : l.Valid) (away : ¬Owned l a) : Outside l a ∧ ¬l.stack.Contains a := by
  have stack : ¬l.stack.Contains a := fun h => away (.inr h)
  exact ⟨Outside.external v (fun h => away (.inl (.inl h)))
    (fun h => away (.inl (.inr (.inl h)))) (fun h => away (.inl (.inr (.inr h)))) stack,stack⟩

end Discv5.NodesRecord
