import ImportedProofs.Secp256k1Sign.DatagramControl
import ImportedProofs.Secp256k1Sign.WhoCopy

namespace Discv5.OnDatagram

open Discv5.RecordBuild.Change (ReadByte window)
open Discv5.OnWhoareyou (Copied)

structure Buffers where
  scratch : Word
  state : Word
  actions : Word
  event : Word

/-- The immutable fields borrowed from the validated event and node. -/
structure Encoded (b : Buffers) (i : Input) (m : ReadByte) : Prop where
  endpoint : ∀ k : Fin 32, window m (b.event + 16) k.val = i.sender.byte k
  count : ∀ j < 8, window m (b.event + 48) j = Action.littleByte (BitVec.ofNat 64 i.packet.size) j
  bytes : ∀ j (hj : j < i.packet.size), window m (b.event + 56) j = i.packet[j].toBitVec
  node : ∀ k : Fin 32, window m (b.state + 72) k.val = i.node[k].toBitVec

def FromEvent (b : Buffers) (i : Input) (m : ReadByte) :=
  ∀ k : Fin 32, window m (b.scratch + 32) k.val = i.sender.byte k

def Canonical (b : Buffers) (i : Input) (m : ReadByte) :=
  ∀ k : Fin 32, window m (b.scratch + 32) k.val = i.sender.canonical k

def Payload (b : Buffers) (i : Input) (m : ReadByte) :=
  ∀ j (hj : j < i.packet.size), window m (b.scratch + 8104) j = i.packet[j].toBitVec

variable {b : Buffers} {i : Input} {m n : ReadByte} {pa : Word → Word}

theorem Encoded.copy_from (h : Encoded b i m)
    (write : Copied pa m n (b.scratch+32) (b.event+16) 32) : FromEvent b i n :=
  fun k => (write.bytes k.val k.isLt).trans (h.endpoint k)

theorem Encoded.copy_payload (h : Encoded b i m)
    (write : Copied pa m n (b.scratch+8104) (b.event+56) i.packet.size) : Payload b i n :=
  fun j hj => (write.bytes j hj).trans (h.bytes j hj)

theorem FromEvent.ipv6 (h : FromEvent b i m) (other : i.sender.family ≠ 4) : Canonical b i m := by
  intro k
  rw [Endpoint.canonical,if_neg (fun both => other both.1)]
  exact h k

theorem FromEvent.ipv4 (h : FromEvent b i m) (four : i.sender.family = 4)
    (keep : ∀ j < 20, window n (b.scratch + 32) j = window m (b.scratch + 32) j)
    (clear : ∀ j < 12, window n (b.scratch + 52) j = 0) : Canonical b i n := by
  intro k
  by_cases lo : k.val < 20
  · simpa [Endpoint.canonical,Nat.not_le.mpr lo] using (keep k.val lo).trans (h k)
  · simp only [Endpoint.canonical,if_pos (And.intro four (Nat.le_of_not_gt lo))]
    have eq : b.scratch + 52 + BitVec.ofNat 64 (k.val - 20) =
        b.scratch + 32 + BitVec.ofNat 64 k.val := by
      have pos : k.val = 20 + (k.val - 20) := by omega
      conv => rhs; rw [pos,BitVec.ofNat_add,← BitVec.add_assoc]
      rw [BitVec.add_assoc b.scratch 32]
      rfl
    simpa only [window,eq] using clear (k.val-20) (by omega)

end Discv5.OnDatagram
