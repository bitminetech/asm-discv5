import ImportedProofs.Discv5PacketEncode.ParentFrame

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {f : Frame} {text : Address → Prop} {m n : Memory}

/-- Only the stack can be written by the prologue and the length checks. -/
def StackChanges (l : Layout) (f : Frame) (text : Address → Prop) (m n : Memory) : Prop :=
  ∀ q, (packetScope l f text).protected q → ¬f.stack.Contains q → n.read8 q = m.read8 q

theorem StackChanges.shared (same : StackChanges l f text m n) (w : Workspace l f i text)
    (q : Address) (hit : (packetScope l f text).shared q) : n.read8 q = m.read8 q :=
  same q (.inl hit) (fun on => w.separate q (.inl on) hit)

theorem StackChanges.arguments (same : StackChanges l f text m n) (w : Workspace l f i text)
    (args : Arguments m l i) : Arguments n l i := by
  have fixed : SameBytes m n l.inputArea := by
    refine ⟨w.valid.inputArea_valid,?_⟩
    intro q hit
    have on := l.input_subset q hit
    exact same q (.inr (.inr (.inl on))) (fun st => w.header q ⟨st,on⟩)
  have packet : SameBytes m n l.packet :=
    ⟨w.valid.packet.1,fun q h => same q (.inr (.inr (.inr h))) (fun st => w.packet q ⟨st,h⟩)⟩
  have held := same.shared w
  exact ⟨args.toInputBytes.preserved w.valid
    ⟨fixed,⟨w.valid.destination.1,fun q h => held q (.inr (.inl h))⟩,
     ⟨w.valid.secret.1,fun q h => held q (.inr (.inr (.inl h)))⟩,
     ⟨w.valid.message.1,fun q h => held q (.inr (.inr (.inr h)))⟩⟩,
    (packet.first w.valid.packetRoom).trans args.capacity⟩

theorem Frame.Valid.local_range (v : f.Valid) {size : Nat} (within : size ≤ f.depth)
    (q : Address) (hit : Discv5.Baseline.Region.Contains
      ⟨f.sp - BitVec.ofNat 64 size,size⟩ q) : f.stack.Contains q := by
  have lower := v.low_address
  have small : size < 2^64 := by have := f.sp.isLt; omega
  have off : (f.sp - BitVec.ofNat 64 size).toNat = f.sp.toNat - size := by
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    omega
  change (f.sp - BitVec.ofNat 64 size).toNat ≤ q.toNat ∧
    q.toNat < (f.sp - BitVec.ofNat 64 size).toNat + size at hit
  change f.low.toNat ≤ q.toNat ∧ q.toNat < f.low.toNat + (f.depth + f.linkSize)
  omega

end Discv5.PacketEncode
