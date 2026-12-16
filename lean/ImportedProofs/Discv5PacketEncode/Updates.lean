import ImportedProofs.Discv5PacketEncode.Loans

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (EncodedByteList)

/-- A word store within one ByteList descriptor. Other words are read
    through the same native memory view, including the saved capacity. -/
structure HeaderStore (m n : Memory) (b : Address) (j : Nat) (value : Address) : Prop where
  atWord : n.read64 (b + BitVec.ofNat 64 (8*j)) = value
  other : ∀ k < 3, k ≠ j → n.read64 (b + BitVec.ofNat 64 (8*k)) =
    m.read64 (b + BitVec.ofNat 64 (8*k))

variable {m n q r : Memory} {b : Address} {j : Nat} {v : Address}

theorem read64_agrees (same : ∀ k < 8, n.read8 (b + BitVec.ofNat 64 k) =
    m.read8 (b + BitVec.ofNat 64 k)) : n.read64 b = m.read64 b := by
  unfold Arm64.Memory.read64
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),
    same 4 (by decide),same 5 (by decide),same 6 (by decide),same 7 (by decide)]

theorem header_separate {j k a c : Nat} (p : Address) (hj : j < 3) (hk : k < 3)
    (ha : a < 8) (hc : c < 8) (diff : k ≠ j) :
    p + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a ≠
      p + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 c := by
  intro eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have nat := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at nat
  omega

theorem HeaderStore.of_bytes (slot : j < 3)
    (written : n.read64 (b + BitVec.ofNat 64 (8*j)) = v)
    (keep : ∀ k < 3, ∀ a < 8, (∀ c < 8, b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a ≠
      b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 c) →
      n.read8 (b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a) =
      m.read8 (b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a)) :
    HeaderStore m n b j v := by
  refine ⟨written,?_⟩
  intro k hk diff
  apply read64_agrees
  exact fun a ha => keep k hk a ha (fun _ hc => header_separate b slot hk ha hc diff)

theorem initial_descriptor {cap count : Nat}
    (first : HeaderStore m n b 2 (BitVec.ofNat 64 count))
    (second : HeaderStore n q b 0 (BitVec.ofNat 64 cap))
    (third : HeaderStore q r b 1 24#64) : Descriptor r b cap count := by
  have capacity := (third.other 0 (by decide) (by decide)).trans second.atWord
  exact ⟨by simpa using capacity,third.atWord,
    (third.other 2 (by decide) (by decide)).trans
      ((second.other 2 (by decide) (by decide)).trans first.atWord)⟩

theorem packet_descriptor {cap count : Nat}
    (capacity : m.read64 b = BitVec.ofNat 64 cap)
    (first : HeaderStore m n b 1 24#64)
    (second : HeaderStore n q b 2 (BitVec.ofNat 64 count)) : Descriptor q b cap count := by
  have saved := (second.other 0 (by decide) (by decide)).trans (first.other 0 (by decide) (by decide))
  have same : q.read64 b = m.read64 b := by simpa using saved
  exact ⟨same.trans capacity,(second.other 1 (by decide) (by decide)).trans first.atWord,second.atWord⟩

theorem Descriptor.preserved {cap count : Nat} (desc : Descriptor m b cap count)
    (same : ∀ k < 24, n.read8 (b + BitVec.ofNat 64 k) = m.read8 (b + BitVec.ofNat 64 k)) :
    Descriptor n b cap count := by
  have word (off : Nat) (bound : off + 8 ≤ 24) :
      n.read64 (b + BitVec.ofNat 64 off) = m.read64 (b + BitVec.ofNat 64 off) := by
    apply read64_agrees
    intro k hk
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega)
  exact ⟨(read64_agrees (fun _ hk => same _ (by omega))).trans desc.size,
    (word 8 (by decide)).trans desc.offset,(word 16 (by decide)).trans desc.length⟩

end Discv5.PacketEncode
