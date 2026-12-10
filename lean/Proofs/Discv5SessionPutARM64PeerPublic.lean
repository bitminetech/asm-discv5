import Proofs.Discv5SessionPutARM64PeerReplay
import Proofs.Discv5SessionPutARM64RawPublicFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind Discv5.SessionFind.ARM64

def PublicLookupRegion (base : Address) (s : State) (a : Address) : Prop :=
  let p := findEntryProxy base s
  (∃ i < 8, a = p.readReg64 .x0+8#64+BitVec.ofNat 64 i) ∨
  (∃ k < 256, ∃ i < 8, a = slotAddress (table p) k+64#64+BitVec.ofNat 64 i) ∨
  (∃ k < 256, ∃ i < 32, a = slotAddress (table p) k+0#64+BitVec.ofNat 64 i) ∨
  (∃ k < 256, ∃ i < 32, a = slotAddress (table p) k+32#64+BitVec.ofNat 64 i) ∨
  (∃ i < 32, a = p.readReg64 .x1+BitVec.ofNat 64 i) ∨
  (∃ i < 32, a = p.readReg64 .x2+BitVec.ofNat 64 i)

theorem entry_peer_public_of_stable {base : Address} (s : State) (other : Memory)
    (stable : ∀ a, PublicLookupRegion base s a → other.cells a = s.mem.cells a) :
    EntryPublicEq base s {s with mem := other} := by
  let p := findEntryProxy base s
  let q := findEntryProxy base {s with mem := other}
  have view : RawFindPublicEq p q := by
    apply raw_find_public_from_frame p q (PublicLookupRegion base s)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro x h; exact stable x h
    · intro i hi; exact Or.inl ⟨i,hi,rfl⟩
    · intro k hk i hi; exact Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩)
    · intro k hk i hi; exact Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩))
    · intro k hk i hi; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,hk,i,hi,rfl⟩)))
    · intro i hi; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
    · intro i hi; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩))))
  exact ⟨view,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Discv5.SessionPut.ARM64
