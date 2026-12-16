import ImportedProofs.Discv5PacketEncode.ClearPrefix

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address)
open Discv5.Baseline (Region)

variable {l : Layout} {f : Frame} {i : Input} {text : Address → Prop}

def Layout.sequenceRegion (l : Layout) : Region := ⟨l.head + 607#64,8⟩

theorem Workspace.sequence_window (w : Workspace l f i text) :
    l.sequenceRegion.Valid ∧ ∀ p, l.sequenceRegion.Contains p → l.header.Contains p := by
  have sub := Segment.slice (off := 607) (count := 8) w.valid.header.1 (by simp [Layout.header])
  exact ⟨sub.1,sub.2⟩

theorem Workspace.sequence_separate (w : Workspace l f i text) {code : Region}
    (mapped : ∀ p, code.Contains p → text p) : code.Disjoint l.sequenceRegion :=
  fun p hp inside => w.separate p (.inr (.inl (w.sequence_window.2 _ inside))) (.inl (mapped p hp))

theorem Workspace.sequence_byte (w : Workspace l f i text) (j : Nat) (hj : j < 8) :
    l.sequenceRegion.Contains (l.head + 607#64 + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset ⟨l.head + 607#64,8⟩ w.sequence_window.1 j hj

end Discv5.PacketEncode
