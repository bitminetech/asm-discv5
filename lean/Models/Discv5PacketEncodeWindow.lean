import Proofs.Baseline

namespace Discv5.PacketEncode
open Discv5.Baseline

/-- The parent owns the source and destination for the full nested call.
    The byte spans passed to the copy routine may be empty. -/
structure CopyWindow (input output : Region) (dst src len : Address) : Prop where
  source : Region.Valid ⟨src,len.toNat⟩
  destination : Region.Valid ⟨dst,len.toNat⟩
  read : ∀ a, Region.Contains ⟨src,len.toNat⟩ a → input.Contains a
  write : ∀ a, Region.Contains ⟨dst,len.toNat⟩ a → output.Contains a
  apart : Region.Disjoint ⟨src,len.toNat⟩ ⟨dst,len.toNat⟩

theorem CopyWindow.separate {input output code : Region} {dst src len : Address}
    (w : CopyWindow input output dst src len) (disjoint : code.Disjoint output) :
    code.Disjoint ⟨dst,len.toNat⟩ := fun a h k => disjoint a h (w.write a k)

end Discv5.PacketEncode
