import ImportedProofs.Secp256k1Sign.StepBody

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

/-- At each visit, the count covers only complete events before the current
    cursor. The remaining byte extent may still be malformed. -/
structure Walk (m : ReadByte) (a stop count : Word) (b : Stream) (p n : Nat) : Prop
    extends Pending m a stop b p n where
  bounded : p+n < 2^64
  counter : 16*count.toNat ≤ p

variable {stop count size kind : Word} {m' : ReadByte} {load : Word → Word}

theorem Pending.start (h : Pending m a stop b 0 n) : Walk m a stop 0 b 0 n :=
  ⟨h,by have := h.position; omega,by decide⟩

theorem Walk.transport (h : Walk m a stop count b p n)
    (kept : ∀ i < n, window m' a i = window m a i) : Walk m' a stop count b p n :=
  ⟨⟨h.position,h.aligned,fun i hi => (kept i hi).trans (h.bytes i hi)⟩,h.bounded,h.counter⟩

theorem Walk.step (h : Walk m a stop count b p n) (x : Item m a stop b p n size kind) :
    (count+1).toNat = count.toNat+1 ∧
    Walk m (a+size) stop (count+1) b (p+size.toNat) (n-size.toNat) := by
  have room := x.enough
  have fits := x.fits
  have bound := h.bounded
  have small := h.counter
  have one : (count+1).toNat = count.toNat+1 := by
    rw [BitVec.toNat_add_of_lt (by change count.toNat + 1 < 2^64; omega)]
    rfl
  exact ⟨one,x.rest,by omega,by omega⟩

theorem Walk.advance (h : Walk m a stop count b p n) (x : Item m a stop b p n size kind)
    (kept : ∀ i < n, window m' a i = window m a i) :
    Walk m' (a+size) stop (count+1) b (p+size.toNat) (n-size.toNat) := by
  apply (h.step x).2.transport
  intro i hi
  have eq := kept (size.toNat + i) (by omega)
  simp only [window,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc] at eq ⊢
  exact eq

theorem Item.size_eq (x : Item m a stop b p n size kind) (view : WordView m load a n) :
    load a = size := by
  have read := x.read view 0 (by have := x.enough; omega) (by decide)
  simpa using read.trans x.sizeRead.symm

end Discv5.Step
