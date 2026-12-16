import ImportedProofs.Discv5PacketEncode.Workspace

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

/-- Ordered data operands of the instructions executed in the parent.
    An unsupported operand cannot discharge a permission obligation. -/
inductive Touch where
  | data (write : Bool) (address : Address) (bytes : Nat)
  | unavailable
  deriving DecidableEq

namespace Touch

def Allowed (l : Layout) (f : Frame) (image : Address → Prop) : Touch → Prop
  | .unavailable => False
  | .data write addr bytes =>
    ∀ j < bytes, let q := addr + BitVec.ofNat 64 j
      if write then (packetScope l f image).exclusive q
      else (packetScope l f image).protected q

def Covered (l : Layout) (f : Frame) (image : Address → Prop) (ops : List Touch) :=
  ∀ e ∈ ops, e.Allowed l f image

variable {l : Layout} {f : Frame} {i : Input} {image : Address → Prop}
    {off n : Nat} {wr : Bool} {xs ys : List Touch}

theorem Covered.nil : Covered l f image [] := by intro e h; cases h

theorem Covered.cons {e : Touch} (first : e.Allowed l f image)
    (tail : Covered l f image xs) : Covered l f image (e :: xs) := by
  intro u h
  rcases List.mem_cons.mp h with rfl | rest
  · exact first
  · exact tail _ rest

theorem Covered.append (first : Covered l f image xs)
    (second : Covered l f image ys) : Covered l f image (xs ++ ys) := by
  intro e h
  exact (List.mem_append.mp h).elim (first e) (second e)

theorem Allowed.inside {r : Region}
    (valid : r.Valid) (room : off + n ≤ r.bytes)
    (owned : ∀ p, r.Contains p → (packetScope l f image).exclusive p) :
    Allowed l f image (.data wr (r.base + BitVec.ofNat 64 off) n) := by
  intro j hj
  have bit := owned _ (caller_region_contains_offset _ valid (off+j) (by omega))
  dsimp only
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  split
  · exact bit
  · exact .inr bit

theorem Allowed.header (w : Workspace l f i image) (room : off + n ≤ 1064) :
    Allowed l f image (.data wr (l.head + BitVec.ofNat 64 off) n) :=
  .inside (off := off) (n := n) w.valid.header.1 room (fun _ hit => .inr (.inl hit))

theorem Allowed.packet (w : Workspace l f i image) (room : off + n ≤ l.packet.bytes) :
    Allowed l f image (.data wr (l.packet.base + BitVec.ofNat 64 off) n) :=
  .inside (off := off) (n := n) w.valid.packet.1 room (fun _ hit => .inr (.inr hit))

theorem Allowed.stack (w : Workspace l f i image) (room : off + n ≤ f.depth + f.linkSize) :
    Allowed l f image (.data wr (f.low + BitVec.ofNat 64 off) n) :=
  Allowed.inside (r := f.stack) (off := off) (n := n) (wr := wr) w.stack.stack_valid room (fun _ hit => .inl hit)

theorem Allowed.message (w : Workspace l f i image) (room : off + n ≤ l.message.bytes) :
    Allowed l f image (.data false (l.message.base + BitVec.ofNat 64 off) n) := by
  intro j hj
  dsimp only
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .inl (.inr (.inr (.inr
    (caller_region_contains_offset _ w.valid.message.1 (off+j) (by omega)))))

end Touch

end Discv5.PacketEncode
