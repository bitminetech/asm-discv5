import ImportedProofs.Discv5SendMessage.RISCV64Children
import ImportedProofs.Discv5SendMessage.Write

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open Discv5.PacketEncode.RISCV64 (patch_word_byte read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 2700000

variable {held : Address → Prop} {p : Placement} {s : Machine}

structure Mapping (p : Placement) (held : Address → Prop) (a : Address) : Prop where
  span : ∀ j < 8, p.physical (a + BitVec.ofNat 64 j) = p.physical a + BitVec.ofNat 64 j
  unique : ∀ q, held q → ∀ j < 8, p.physical q = p.physical (a+BitVec.ofNat 64 j) →
    q = a + BitVec.ofNat 64 j

theorem word_effect (p : Placement) (s : Machine) (a x : Address) (grant : Mapping p held a) :
    WordEffect held (ramView p s) (ramView p (patchWord s (p.physical a) x)) a x := by
  constructor
  · apply read_word
    intro j hj
    change ((patchWord s _ x).mem[(p.physical (a + BitVec.ofNat 64 j)).toNat]?).getD 0 = _
    rw [grant.span _ hj,patch_word_byte _ _ _ _ hj]
    rfl
  · intro q h away
    change ((patchWord s _ x).mem[(p.physical q).toNat]?).getD 0 =
      (s.mem[(p.physical q).toNat]?).getD 0
    rw [patch_word_outside]
    intro j hj eq
    exact away ⟨j,hj,grant.unique q h j hj (eq.trans (grant.span j hj).symm)⟩

theorem flag_effect (base work : Address) (grant : Mapping p held (work+1200+32)) :
    WordEffect held (ramView p s) (ramView p (flagged p s base work)) (work+1200+32) (0) :=
  word_effect p s (work+1200+32) (0) grant

theorem sequence_effect (base slot n : Address) (grant : Mapping p held (slot+104)) :
    WordEffect held (ramView p s) (ramView p (sequenceUpdate p base slot n s)) (slot+104) (n+1) :=
  word_effect p s (slot+104) (n+1) grant

theorem stamp_effect (base slot n : Address) (grant : Mapping p held (slot+64)) :
    WordEffect held (ramView p s) (ramView p (stampUpdate p base slot n s)) (slot+64) (n+1) :=
  word_effect p s (slot+64) (n+1) grant

theorem probe_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+13096) q → held q)
    (span : ∀ j < 3, Mapping p held (work+13096+BitVec.ofNat 64 (8*j))) :
    HeaderEffect held (ramView p s) (ramView p (probeHeader p base work s)) (work+13096) 48 4 := by
  let b := work+13096
  let t := patchWord s (p.physical (b+16)) 4
  let u := patchWord t (p.physical (b+0)) 48
  exact header_effect grant
    (word_effect p s (b+16) 4 (span 2 (by decide)))
    (word_effect p t (b+0) 48 (span 0 (by decide)))
    (word_effect p u (b+8) 24 (span 1 (by decide)))

theorem output_effect (base work : Address)
    (grant : ∀ q, HeaderAt (work+6776) q → held q)
    (span : ∀ j < 3, Mapping p held (work+6776+BitVec.ofNat 64 (8*j))) :
    HeaderEffect held (ramView p s) (ramView p (outputHeader p base work s)) (work+6776) 1304 0 := by
  let b := work+6776
  let t := patchWord s (p.physical (b+16)) 0
  let u := patchWord t (p.physical (b+0)) 1304
  exact header_effect grant
    (word_effect p s (b+16) 0 (span 2 (by decide)))
    (word_effect p t (b+0) 1304 (span 0 (by decide)))
    (word_effect p u (b+8) 24 (span 1 (by decide)))

end Discv5.SendMessage.RISCV64
