import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame
import ImportedProofs.Discv5PacketEncode.ARM64Descriptors

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

open Arm64
open Discv5.Bucket.ARM64 (read64_write64 write64_outside)


variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

theorem word_frame (m : Memory) (b : Address) (v : Address) (j : Nat) (slot : j < 3)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    WriteFrame l f text m (m.write64 (b + BitVec.ofNat 64 (8*j)) v) ⟨b,24⟩ := by
  refine ⟨fit,?_⟩
  intro q h _ away
  have hit (k : Nat) (hk : k < 8) : Crypto.Baseline.Region.Contains ⟨b,24⟩
      (b + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ fit _ (by change 8*j + k < 24; omega)
  unfold Memory.read8
  rw [write64_outside]
  rintro ⟨k,hk,eq⟩
  exact away (eq.symm ▸ hit k hk)

theorem init_frame (m : Memory) (b : Address) (cap n : Nat)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    WriteFrame l f text m
      (((m.write64 (b + 16#64) (BitVec.ofNat 64 n)).write64 b (BitVec.ofNat 64 cap)).write64 (b + 8#64) 24#64) ⟨b,24⟩ := by
  have first := word_frame (l := l) (f := f) (text := text) m b (BitVec.ofNat 64 n) 2 (by decide) fit
  have second := word_frame (l := l) (f := f) (text := text) (m.write64 (b + 16#64) (BitVec.ofNat 64 n)) b
    (BitVec.ofNat 64 cap) 0 (by decide) fit
  simp only [Nat.mul_zero,BitVec.add_zero] at second
  exact (first.join second).join (word_frame _ b 24#64 1 (by decide) fit)

theorem publish_frame (m : Memory) (b : Address) (n : Nat)
    (fit : Crypto.Baseline.Region.Valid ⟨b,24⟩) :
    WriteFrame l f text m
      ((m.write64 (b + 8#64) 24#64).write64 (b + 16#64) (BitVec.ofNat 64 n)) ⟨b,24⟩ :=
  (word_frame m b 24#64 1 (by decide) fit).join
    (word_frame _ b (BitVec.ofNat 64 n) 2 (by decide) fit)

end Discv5.PacketEncode.ARM64
