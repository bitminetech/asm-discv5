import ImportedProofs.Discv5PacketEncode.RISCV64CopyFrame
import ImportedProofs.Discv5PacketEncode.RISCV64Descriptors

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)


variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

theorem word_frame {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨b,24⟩ y → (packetScope l f text).exclusive y)
    (s : Machine) (v : Address) (j : Nat) (slot : j < 3)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    WriteFrame l f text (ramView p s)
      (ramView p (patchWord s (p.physical (b + BitVec.ofNat 64 (8*j))) v)) ⟨b,24⟩ := by
  refine ⟨fit,?_⟩
  intro q h _ away
  have hit (k : Nat) (hk : k < 8) : Crypto.Baseline.Region.Contains ⟨b,24⟩
      (b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ fit _ (by change 8*j + k < 24; omega)
  change ((patchWord s _ v).mem[(p.physical q).toNat]?).getD 0 =
    (s.mem[(p.physical q).toNat]?).getD 0
  rw [patch_word_outside]
  intro k hk eq
  rw [← mapping.contiguous j slot k hk] at eq
  exact away ((unique q h _ (owned _ (hit k hk)) (congrArg BitVec.toNat eq)).symm ▸ hit k hk)

theorem init_frame {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨b,24⟩ y → (packetScope l f text).exclusive y)
    (s : Machine) (cap n : Nat)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    let t := writeSlot p s (b+16#64) (BitVec.ofNat 64 n)
    let u := writeSlot p t b (BitVec.ofNat 64 cap)
    WriteFrame l f text (ramView p s)
      (ramView p (writeSlot p u (b+8#64) 24#64)) ⟨b,24⟩ := by
  have first := word_frame (l := l) (f := f) (text := text) mapping unique owned s (BitVec.ofNat 64 n) 2 (by decide) fit
  have second := word_frame (l := l) (f := f) (text := text) mapping unique owned (writeSlot p s (b+16#64) (BitVec.ofNat 64 n))
    (BitVec.ofNat 64 cap) 0 (by decide) fit
  simp only [Nat.mul_zero,BitVec.add_zero] at second
  exact (first.join second).join (word_frame mapping unique owned _ 24#64 1 (by decide) fit)

theorem publish_frame {p : Placement} {b : Address} (mapping : HeaderMapping p b)
    (unique : UniqueBacking p l f text)
    (owned : ∀ y, Crypto.Baseline.Region.Contains ⟨b,24⟩ y → (packetScope l f text).exclusive y)
    (s : Machine) (n : Nat)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    let t := writeSlot p s (b+8#64) 24#64
    WriteFrame l f text (ramView p s)
      (ramView p (writeSlot p t (b+16#64) (BitVec.ofNat 64 n))) ⟨b,24⟩ :=
  (word_frame mapping unique owned s 24#64 1 (by decide) fit).join
    (word_frame mapping unique owned _ (BitVec.ofNat 64 n) 2 (by decide) fit)

end Discv5.PacketEncode.RISCV64
