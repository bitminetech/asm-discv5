import ImportedProofs.Discv5OnAddNode.Footprint
import Proofs.Discv5OnAddNodeSnapshot

namespace Discv5.OnAddNode
open Discv5.Baseline

/-- ByteList extents come from independent loans. Headers agree with those
    extents and the dispatch tag. No validation of record contents is required. -/
structure Headers (l : Layout) (m : Reader) : Prop where
  scratchFits : l.workspace.size < 2^64
  eventFits : l.event.size < 2^64
  scratchSize : m.word l.workspace.base = BitVec.ofNat 64 l.workspace.size
  eventSize : m.word l.event.base = BitVec.ofNat 64 l.event.size
  kind : m.word (l.event.base+8#64) = 2#64

def Layout.returnSlot (l : Layout) : Region := ⟨l.sp,l.target.linkBytes⟩

def Borrowed (l : Layout) (a : Address) :=
  l.workspace.Contains a ∨ l.stack.Contains a ∨ l.stateRegion.Contains a ∨
    l.event.Contains a ∨ l.returnSlot.Contains a

def PrivateWrite (l : Layout) (a : Address) :=
  l.workspace.Contains a ∨ l.stack.Contains a ∨ l.stateRegion.Contains a

/-- Concurrent data accesses are allowed outside exclusive regions.
    Shared inputs and the return slot must remain stable until return. -/
structure Compatible (l : Layout) (peerRead peerWrite : Address → Prop) : Prop where
  reads : ∀ a, peerRead a → ¬PrivateWrite l a
  writes : ∀ a, peerWrite a → ¬Borrowed l a

def Covers (test : Address → Prop) (x : Address × Nat) :=
  ∀ i < x.2, test (x.1 + BitVec.ofNat 64 i)

structure AccessRights (l : Layout) (read write : Address → Prop) : Prop where
  readStack : ∀ a, l.stack.Contains a → read a
  readEvent : ∀ a, l.event.Contains a → read a
  readLink : ∀ a, l.returnSlot.Contains a → read a
  writeStack : ∀ a, l.stack.Contains a → write a
  writeWork : ∀ a, l.workspace.Contains a → write a

variable {l : Layout} {read write peerRead peerWrite : Address → Prop} {x : Address × Nat}

theorem CanRead.grant (h : CanRead l x) (g : AccessRights l read write) : Covers read x := by
  intro i hi
  rcases h with stack | event | ⟨arch,link⟩
  · exact g.readStack _ (stack i hi)
  · exact g.readEvent _ (event i hi)
  · apply g.readLink
    rw [Layout.returnSlot,arch]
    exact link i hi

theorem CanWrite.grant (h : CanWrite l x) (g : AccessRights l read write) : Covers write x := by
  intro i hi
  exact h.elim (fun stack => g.writeStack _ (stack i hi)) (fun work => g.writeWork _ (work i hi))

theorem Compatible.read_safe (c : Compatible l peerRead peerWrite) (h : CanRead l x) :
    Covers (fun a => ¬peerWrite a) x := by
  intro i hi access
  apply c.writes _ access
  rcases h with stack | event | ⟨arch,link⟩
  · exact .inr (.inl (stack i hi))
  · exact .inr (.inr (.inr (.inl (event i hi))))
  · refine .inr (.inr (.inr (.inr ?_)))
    rw [Layout.returnSlot,arch]
    exact link i hi

theorem Compatible.write_safe (c : Compatible l peerRead peerWrite) (h : CanWrite l x) :
    Covers (fun a => ¬peerWrite a ∧ ¬peerRead a) x := by
  intro i hi
  have inside : l.workspace.Contains (x.1+BitVec.ofNat 64 i) ∨ l.stack.Contains (x.1+BitVec.ofNat 64 i) :=
    h.elim (fun stack => .inr (stack i hi)) (fun work => .inl (work i hi))
  exact ⟨fun w => c.writes _ w (inside.imp_right Or.inl),fun r => c.reads _ r (inside.imp_right Or.inl)⟩

theorem empty_link (h : l.target.linkBytes = 0) (a : Address) : ¬l.returnSlot.Contains a := by
  simp only [Layout.returnSlot,Region.Contains,h,Nat.add_zero]
  omega

theorem byte_index {r : Region} {a : Address} (hit : r.Contains a) :
    ∃ i, i+1 ≤ r.size ∧ a = r.base + BitVec.ofNat 64 i := by
  unfold Region.Contains at hit
  refine ⟨a.toNat-r.base.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.toNat-r.base.toNat < 2^64),
    Nat.add_sub_of_le hit.1,Nat.mod_eq_of_lt a.isLt]

end Discv5.OnAddNode
