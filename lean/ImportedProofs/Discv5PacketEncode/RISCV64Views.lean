import ImportedProofs.Discv5PacketEncode.Updates
import Proofs.Discv5PacketEncodeRISCV64Lists

import Proofs.Discv5BucketARM64Memory

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

noncomputable def ramView (p : Placement) (s : Machine) : Arm64.Memory :=
  Arm64.Memory.ofFn (view p s).byteAt

structure HeaderMapping (p : Placement) (b : Address) : Prop where
  contiguous : ∀ j < 3, ∀ c < 8, p.physical (b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 c) =
    p.physical (b + BitVec.ofNat 64 (8*j)) + BitVec.ofNat 64 c
  distinct : ∀ j < 3, ∀ k < 3, ∀ a < 8, ∀ c < 8,
    p.physical (b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a) =
    p.physical (b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 c) →
    b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a = b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 c

theorem read_word (m : Arm64.Memory) (b v : Address)
    (bytes : ∀ k < 8, m.read8 (b + BitVec.ofNat 64 k) = (v >>> (8*k)).setWidth 8) :
    m.read64 b = v := by
  unfold Arm64.Memory.read64
  rw [bytes 0 (by decide),bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide),
    bytes 4 (by decide),bytes 5 (by decide),bytes 6 (by decide),bytes 7 (by decide)]
  exact Discv5.Bucket.ARM64.packed_wordBytes v

theorem header_store {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (s : Machine) (v : Address) (j : Nat) (slot : j < 3) :
    HeaderStore (ramView p s)
      (ramView p (patchWord s (p.physical (b + BitVec.ofNat 64 (8*j))) v)) b j v := by
  apply HeaderStore.of_bytes slot
  · apply read_word
    intro k hk
    change ((patchWord s _ v).mem[(p.physical
      (b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
    rw [mapping.contiguous j slot k hk,patch_word_byte _ _ _ _ hk]
    rfl
  · intro k hk a ha diff
    let addr := b + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a
    change ((patchWord s _ v).mem[(p.physical addr).toNat]?).getD 0 =
      (s.mem[(p.physical addr).toNat]?).getD 0
    rw [patch_word_outside]
    intro c hc eq
    rw [← mapping.contiguous j slot c hc] at eq
    exact diff c hc (mapping.distinct j slot k hk a ha c hc eq)

noncomputable def writeSlot (p : Placement) (s : Machine) (a x : Address) :=
  patchWord s (p.physical a) x

theorem init_words {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (s : Machine) (cap n : Nat) :
    let t := writeSlot p s (b+16#64) (BitVec.ofNat 64 n)
    let u := writeSlot p t b (BitVec.ofNat 64 cap)
    Descriptor (ramView p (writeSlot p u (b+8#64) 24#64)) b cap n := by
  let t := writeSlot p s (b+16#64) (BitVec.ofNat 64 n)
  have second := header_store mapping t (BitVec.ofNat 64 cap) 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at second
  exact initial_descriptor (header_store mapping s _ 2 (by decide)) second
    (header_store mapping _ 24#64 1 (by decide))

theorem publish_words {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (s : Machine) (cap n : Nat) (size : (ramView p s).read64 b = BitVec.ofNat 64 cap) :
    let t := writeSlot p s (b+8#64) 24#64
    Descriptor (ramView p (writeSlot p t (b+16#64) (BitVec.ofNat 64 n))) b cap n :=
  packet_descriptor size (header_store mapping s 24#64 1 (by decide))
    (header_store mapping _ _ 2 (by decide))

end Discv5.PacketEncode.RISCV64
