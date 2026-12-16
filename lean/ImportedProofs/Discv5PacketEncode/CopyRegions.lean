import ImportedProofs.Discv5PacketEncode.ParentFrame
import ImportedProofs.Discv5PacketEncode.Access

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Discv5.Baseline (Address Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {f : Frame} {text : Address → Prop}
  {source target : Region}

def CopySource (l : Layout) (f : Frame) (text : Address → Prop) (r : Region) : Prop :=
  ∀ q, r.Contains q → (packetScope l f text).protected q ∧ ¬f.childLink.Contains q

def CopyTarget (l : Layout) (f : Frame) (text : Address → Prop) (r : Region) : Prop :=
  ∀ q, r.Contains q → (packetScope l f text).exclusive q ∧ ¬f.childLink.Contains q

structure CopyRegions (l : Layout) (f : Frame) (text : Address → Prop)
    (source target : Region) : Prop where
  read : CopySource l f text source
  write : CopyTarget l f text target
  apart : source.Disjoint target

theorem CopyTarget.as_read (h : CopyTarget l f text target) : CopySource l f text target :=
  fun p hp => ⟨.inr (h p hp).1,(h p hp).2⟩

theorem CopyTarget.outside (h : CopyTarget l f text target) (w : Workspace l f i text)
    {code : Region} (mapped : ∀ p, code.Contains p → text p) : code.Disjoint target :=
  fun p x y => w.separate p (h _ y).1 (.inl (mapped p x))

theorem CopyTarget.header (w : Workspace l f i text)
    (inside : ∀ p, target.Contains p → l.header.Contains p) : CopyTarget l f text target :=
  fun p h => ⟨.inr (.inl (inside p h)),
    fun link => w.header _ ⟨(w.stack.area_address 1).2.2 _ link,inside p h⟩⟩

theorem CopyTarget.output (w : Workspace l f i text) :
    CopyTarget l f text (nativeRegion l.output) := by
  have sub : Segment.Inside l.output l.header := Segment.slice (off := 528) (count := 536)
    w.valid.header.1 (by simp [Layout.header])
  exact CopyTarget.header w sub.2

theorem CopyTarget.packet (w : Workspace l f i text) :
    CopyTarget l f text (nativeRegion l.packet) :=
  fun _ h => ⟨.inr (.inr h),fun link => w.packet _ ⟨(w.stack.area_address 1).2.2 _ link,h⟩⟩

theorem CopyTarget.slot (w : Workspace l f i text) (j : Fin 8) (ne : j ≠ 1) :
    CopyTarget l f text (nativeRegion (f.area j)) :=
  fun _ h => ⟨.inl ((w.stack.area_address j).2.2 _ h),
    fun link => w.stack.area_disjoint ne _ ⟨h,link⟩⟩

namespace CopyRegions

theorem record (w : Workspace l f i text) :
    CopyRegions l f text (nativeRegion l.inputArea) (nativeRegion l.output) :=
  ⟨(CopyTarget.header (target := nativeRegion l.inputArea) w l.input_subset).as_read,
    CopyTarget.output w,fun q a b => l.input_disjoint w.valid q ⟨a,b⟩⟩

theorem field (w : Workspace l f i text) (k : Field) :
    CopyRegions l f text (nativeRegion l.inputArea) (nativeRegion (k.owner l)) := by
  unfold Field.owner
  split
  · exact ⟨(record w).read,CopyTarget.packet w,
      fun q a b => w.valid.statePrivate l.packet (by simp) q ⟨l.input_subset q a,b⟩⟩
  · exact record w

theorem literal (w : Workspace l f i text) (mapped : ∀ p, source.Contains p → text p) :
    CopyRegions l f text source (nativeRegion l.output) :=
  ⟨fun _ h => ⟨.inl (.inl (mapped _ h)),
    fun link => w.stack_shared _ ((w.stack.area_address 1).2.2 _ link) (.inl (mapped _ h))⟩,
    CopyTarget.output w,(CopyTarget.output w).outside w mapped⟩

theorem segment (w : Workspace l f i text) (k : Segment) :
    CopyRegions l f text (nativeRegion (k.inputOwner l f)) (nativeRegion (k.outputOwner l f)) := by
  cases k with
  | plain =>
    exact ⟨(CopyTarget.header (target := nativeRegion l.header) w (fun _ h => h)).as_read,
      CopyTarget.slot w 2 (by decide),fun q x y => w.header q ⟨(w.stack.area_address 2).2.2 q y,x⟩⟩
  | masked => exact ⟨(CopyTarget.slot w 3 (by decide)).as_read,CopyTarget.packet w,
      fun q x y => w.packet q ⟨(w.stack.area_address 3).2.2 q x,y⟩⟩
  | sealedBody => exact ⟨(CopyTarget.slot w 4 (by decide)).as_read,CopyTarget.packet w,
      fun q x y => w.packet q ⟨(w.stack.area_address 4).2.2 q x,y⟩⟩

end CopyRegions

theorem DataRights.protected {read write : Address → Prop} (h : DataRights l f read write)
    (literal : ∀ p, text p → read p) (q : Address) (owned : (packetScope l f text).protected q) :
    read q := by
  rcases owned with ((hcode | buf) | privateBuf)
  · exact literal _ hcode
  · exact h.readable q (.inl (.inr buf))
  · exact h.readable q (.inr privateBuf)

end Discv5.PacketEncode
