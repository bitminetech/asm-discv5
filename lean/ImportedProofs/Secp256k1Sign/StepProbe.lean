import ImportedProofs.Secp256k1Sign.StepScan

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {size kind stop : Word} {load : Word → Word}

theorem WordView.prefix (view : WordView m load a n) {k : Nat} (fits : k ≤ n) :
    WordView m load a k :=
  fun j hj => view j (by omega)

theorem WordView.suffix (view : WordView m load a n) {k : Nat} (fits : k ≤ n)
    (aligned : k % 8 = 0) :
    WordView m load (a + BitVec.ofNat 64 k) (n-k) := by
  intro j small same i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact view (k+j) (by omega) (by omega) i hi

theorem Item.suffix (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    WordView m load (a+size) (n-size.toNat) := by
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using view.suffix h.fits h.align

theorem Item.read (h : Item m a stop b p n size kind) (view : WordView m load a n)
    (k : Nat) (fits : k+8 ≤ size.toNat) (aligned : k%8 = 0) :
    load (a + BitVec.ofNat 64 k) = word b (p+k) :=
  h.data.load (view.prefix h.fits) k fits aligned

theorem Item.bounds (h : Item m a stop b p n size kind) (k : Nat) (fits : k+8 ≤ size.toNat) :
    a.toNat + k + 8 ≤ stop.toNat := by
  have pos := h.rest.position
  have inc := h.progress
  rw [BitVec.lt_def,BitVec.toNat_add] at inc
  rw [BitVec.toNat_add] at pos
  omega

def familyAt (load : Word → Word) (a : Word) : Bool :=
  load (a+24) == 4 || load (a+24) == 6

theorem Item.family (h : Item m a stop b p n size kind) (view : WordView m load a n)
    (fits : 32 ≤ size.toNat) : familyAt load a = Step.family b p := by
  have read : load (a+24) = word b (p+24) := h.read view 24 fits (by decide)
  rw [familyAt,Step.family,read]

theorem Item.key (h : Item m a stop b p n size kind)
    (fits : 48 ≤ size.toNat) {len : Nat} (small : len ≤ 16) :
    ∀ i < len, window m (a+24) i = Step.key b p i := by
  intro i hi
  exact h.data.slice 24 i (by omega)

end Discv5.Step
