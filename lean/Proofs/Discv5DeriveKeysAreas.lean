import Proofs.Discv5DeriveKeysHashFrame

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

structure Areas (frame : Region) (b : ExpandBuffers) (start depth gap : Nat) : Prop where
  prk : Window frame b.prk (start + depth + gap + 288) 56
  info : Window frame b.info (start + depth + gap + 344) 120
  length : Window frame b.lengthRegion (start + depth + gap + 464) 8
  scratch : Window frame b.scratch (start + depth + gap + 472) 224
  output : Window frame b.output (start + depth + gap + 696) 56
  stack : Window frame b.stack start depth

variable {frame r : Region} {b : ExpandBuffers} {start depth gap : Nat} {code : Address → Prop}

theorem Areas.exclusive (w : Areas frame b start depth gap) (p : Address)
    (hit : (b.scope code).exclusive p) : frame.Contains p := by
  rcases hit with scratch | out | borrowed
  · exact w.scratch.inside p scratch
  · exact w.output.inside p out
  · exact w.stack.inside p borrowed

theorem Areas.protected (w : Areas frame b start depth gap) (p : Address)
    (hit : (b.scope code).protected p) : code p ∨ frame.Contains p := by
  rcases hit with (text | prk | info | len) | writable
  · exact .inl text
  · exact .inr (w.prk.inside p prk)
  · exact .inr (w.info.inside p info)
  · exact .inr (w.length.inside p len)
  · exact .inr (w.exclusive p writable)

theorem Areas.valid (w : Areas frame b start depth gap)
    (away : ∀ p, code p → ¬ frame.Contains p) : b.Valid code :=
  ⟨w.prk.valid, w.info.valid, w.length.valid, w.scratch.valid, w.output.valid, w.stack.valid,
    ⟨w.scratch.apart w.prk (by omega), w.scratch.apart w.info (by omega),
      w.scratch.apart w.length (by omega)⟩,
    ⟨w.output.apart w.prk (by omega), w.output.apart w.info (by omega),
      w.output.apart w.length (by omega)⟩,
    ⟨w.stack.apart w.prk (by omega), w.stack.apart w.info (by omega),
      w.stack.apart w.length (by omega)⟩,
    w.scratch.apart w.output (by omega), w.stack.apart w.scratch (by omega),
    w.stack.apart w.output (by omega), fun p text hit => away p text (w.exclusive p hit)⟩

theorem Window.read {off n : Nat} (w : Window frame r off n) {m : Memory}
    (g : ∀ p, frame.Contains p → m.canRead p 1 = true)
    (width : Nat) (bound : width ≤ r.bytes) : m.canRead r.base width = true := by
  simpa only [BitVec.add_zero] using caller_region_read m r w.valid
    (fun p hit => g p (w.inside p hit)) 0 width (by omega)

theorem Window.write {off n : Nat} (w : Window frame r off n) {m : Memory}
    (g : ∀ p, frame.Contains p → m.canWrite p 1 = true) : m.canWrite r.base r.bytes = true := by
  simpa only [BitVec.add_zero] using caller_region_write m r w.valid
    (fun p hit => g p (w.inside p hit)) 0 r.bytes (by omega)

end Discv5.DeriveKeys
