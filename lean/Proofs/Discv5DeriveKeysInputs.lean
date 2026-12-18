import Proofs.Discv5DeriveKeysPayload

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Buffers where
  scalar : Address
  peer : Address
  challenge : Address
  ids : Address
  keys : Address

def Buffers.privateKey (b : Buffers) : Region := ⟨b.scalar, 32⟩
def Buffers.publicKey (b : Buffers) : Region := ⟨b.peer, 33⟩
def Buffers.salt (b : Buffers) : Region := ⟨b.challenge, 63⟩
def Buffers.parties (b : Buffers) : Region := ⟨b.ids, 64⟩
def Buffers.output (b : Buffers) : Region := ⟨b.keys, 32⟩

def Buffers.shared (b : Buffers) (a : Address) : Prop :=
  b.privateKey.Contains a ∨ b.publicKey.Contains a ∨ b.salt.Contains a ∨ b.parties.Contains a

structure Buffers.Valid (b : Buffers) (stack : Region) : Prop where
  scalar : b.privateKey.Valid
  peer : b.publicKey.Valid
  challenge : b.salt.Valid
  parties : b.parties.Valid
  keys : b.output.Valid
  align : b.scalar.toNat % 8 = 0 ∧ b.peer.toNat % 8 = 0 ∧ b.challenge.toNat % 8 = 0 ∧
    b.ids.toNat % 8 = 0 ∧ b.keys.toNat % 8 = 0
  apart : ∀ a, stack.Contains a ∨ b.output.Contains a → ¬ b.shared a
  distinct : stack.Disjoint b.output

def vectorAt (m : Memory) (p : Address) (n : Nat) : Vector UInt8 n :=
  ⟨(octets m p n).toArray, by simp [octets]⟩

def Buffers.input (b : Buffers) (m : Memory) : Input :=
  ⟨vectorAt m b.scalar 32, vectorAt m b.peer 33, vectorAt m b.challenge 63,
    vectorAt m b.ids 32, vectorAt m (b.ids + 32#64) 32⟩

structure Reads (m : Memory) (b : Buffers) (i : Input) : Prop where
  privateKey : octets m b.scalar 32 = i.privateKey.toList
  publicKey : octets m b.peer 33 = i.publicKey.toList
  challenge : octets m b.challenge 63 = i.challenge.toList
  ids : octets m b.ids 64 = participants i

theorem Buffers.reads (b : Buffers) (m : Memory) : Reads m b (b.input m) := by
  constructor <;> simp [Buffers.input, vectorAt, participants]
  have split := List.take_append_drop 32 (octets m b.ids 64)
  rw [IDVerify.octets_take _ _ _ _ (by decide), IDVerify.octets_drop] at split
  exact split.symm

theorem octets_preserved {m n : Memory} (b : Region) (ok : b.Valid)
    (same : ∀ a, b.Contains a → n.cells a = m.cells a) :
    octets n b.base b.bytes = octets m b.base b.bytes := by
  apply List.ext_getElem
  · simp [octets]
  · intro i member _
    have inside : i < b.bytes := by simpa [octets] using member
    simp only [octets, List.getElem_map, List.getElem_range, Memory.read8,
      same _ (caller_region_contains_offset b ok i inside)]

theorem Reads.keep {m n : Memory} {b : Buffers} {i : Input} {stack : Region}
    (h : Reads m b i) (layout : b.Valid stack)
    (same : ∀ a, ¬ stack.Contains a → ¬ b.output.Contains a → n.cells a = m.cells a) :
    Reads n b i := by
  have stable (a : Address) (shared : b.shared a) : n.cells a = m.cells a :=
    same a (fun hs => layout.apart a (.inl hs) shared) (fun ho => layout.apart a (.inr ho) shared)
  exact ⟨(octets_preserved _ layout.scalar (fun a ha => stable a (.inl ha))).trans h.privateKey,
    (octets_preserved _ layout.peer (fun a ha => stable a (.inr (.inl ha)))).trans h.publicKey,
    (octets_preserved _ layout.challenge (fun a ha => stable a (.inr (.inr (.inl ha))))).trans h.challenge,
    (octets_preserved _ layout.parties (fun a ha => stable a (.inr (.inr (.inr ha))))).trans h.ids⟩

end Discv5.DeriveKeys
