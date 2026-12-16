import ImportedProofs.Discv5PacketEncode.SegmentBounds
import Proofs.Borrow

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region BorrowScope CallAccess EnvironmentAccess)
open Segment (Inside)

set_option maxRecDepth 29000
set_option maxHeartbeats 2000000

def Layout.counterBlock (l : Layout) : Region := ⟨l.head,16⟩
def Layout.nonceBlock (l : Layout) : Region := ⟨l.head + 16#64,12⟩
def Layout.maskingBlock (l : Layout) : Region := ⟨l.dest,16⟩

/-- The image predicate includes code, tables, and protocol literals of
    PacketEncode and all linked children. The raw message and keys may alias. -/
def packetScope (l : Layout) (f : Frame) (image : Address → Prop) : BorrowScope where
  shared p := image p ∨ l.destination.Contains p ∨ l.secret.Contains p ∨ l.message.Contains p
  exclusive p := f.stack.Contains p ∨ l.header.Contains p ∨ l.packet.Contains p

structure Workspace (l : Layout) (f : Frame) (i : Input) (image : Address → Prop) : Prop where
  valid : l.Valid i
  stack : f.Valid
  header : f.stack.Disjoint l.header
  packet : f.stack.Disjoint l.packet
  separate : ∀ p, (packetScope l f image).exclusive p → ¬(packetScope l f image).shared p

structure Delegation (outer inner : BorrowScope) : Prop where
  read : ∀ p, inner.protected p → outer.protected p
  write : ∀ p, inner.exclusive p → outer.exclusive p

theorem Delegation.access {outer inner : BorrowScope} (inside : Delegation outer inner)
    {e} (grant : CallAccess inner e) : CallAccess outer e :=
  ⟨fun p h => inside.read p (grant.1 p h),fun p h => inside.write p (grant.2.1 p h),grant.2.2⟩

theorem Delegation.peer {outer inner : BorrowScope} (inside : Delegation outer inner)
    {e} (grant : EnvironmentAccess outer e) : EnvironmentAccess inner e :=
  ⟨fun p h => grant.1 p (inside.write p h),fun p h => grant.2.1 p (inside.read p h),
   fun p h => grant.2.2.1 p (inside.read p h),fun p h => grant.2.2.2 p (inside.read p h)⟩

variable {l : Layout} {i : Input} {f : Frame} {image : Address → Prop}

theorem Layout.Valid.cipher_regions (v : l.Valid i) :
    Inside l.counterBlock l.header ∧ Inside l.nonceBlock l.header ∧
    Inside l.output l.header ∧ Inside l.maskingBlock l.destination := by
  have first := Segment.slice (off := 0) (count := 16) v.header.1 (by simp [Layout.header])
  have key := Segment.slice (off := 0) (count := 16) v.destination.1 (by simp [Layout.destination])
  refine ⟨?_,Segment.slice (off := 16) v.header.1 (by simp [Layout.header]),
    Segment.slice (off := 528) v.header.1 (by simp [Layout.header]),?_⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,Layout.header,Layout.counterBlock] using first
  · simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,Layout.destination,Layout.maskingBlock] using key

theorem Frame.Valid.ctr_area (h : f.Valid) : Inside f.ctr f.stack := by
  refine ⟨h.ctr_inside.1,?_⟩
  intro p hp
  exact (h.ctr_inside.2 p hp).elim ((h.area_address 0).2.2 p) ((h.area_address 1).2.2 p)

theorem Frame.Valid.ctr_apart (h : f.Valid) (j : Fin 8) (low : 2 ≤ j.val) :
    f.ctr.Disjoint (f.area j) := by
  rintro p ⟨hp,hj⟩
  rcases h.ctr_inside.2 p hp with hit | hit
  · exact h.area_disjoint (j := 0) (k := j) (by omega) p ⟨hit,hj⟩
  · exact h.area_disjoint (j := 1) (k := j) (by omega) p ⟨hit,hj⟩

namespace Workspace

theorem stack_shared (w : Workspace l f i image) (p) (onStack : f.stack.Contains p) :
    ¬(packetScope l f image).shared p :=
  w.separate p (.inl onStack)

theorem stack_header (w : Workspace l f i image) (p) (onStack : f.stack.Contains p) :
    ¬l.header.Contains p := fun h => w.header p ⟨onStack,h⟩

theorem mask_exclusive (w : Workspace l f i image) {p}
    (hit : f.ctr.Contains p ∨ f.masked.Contains p) :
    f.stack.Contains p ∧ ¬f.plain.Contains p := by
  rcases hit with inCtr | inOut
  · exact ⟨w.stack.ctr_area.2 p inCtr,fun h => w.stack.ctr_apart 2 (by decide) p ⟨inCtr,h⟩⟩
  · exact ⟨(w.stack.area_address 3).2.2 p inOut,
      fun h => w.stack.area_disjoint (j := 3) (k := 2) (by decide) p ⟨inOut,h⟩⟩

theorem seal_exclusive (w : Workspace l f i image) {p}
    (hit : f.gcm.Contains p ∨ f.ciphertext.Contains p) :
    f.stack.Contains p ∧ ¬f.childLink.Contains p := by
  rcases hit with inGcm | inOut
  · exact ⟨(w.stack.area_address 0).2.2 p inGcm,
      fun h => w.stack.area_disjoint (j := 0) (k := 1) (by decide) p ⟨inGcm,h⟩⟩
  · exact ⟨(w.stack.area_address 4).2.2 p inOut,
      fun h => w.stack.area_disjoint (j := 4) (k := 1) (by decide) p ⟨inOut,h⟩⟩

end Workspace

end Discv5.PacketEncode
