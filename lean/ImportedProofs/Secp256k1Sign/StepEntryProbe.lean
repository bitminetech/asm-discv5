import ImportedProofs.Secp256k1Sign.StepProbe

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {size kind stop : Word} {load : Word → Word}

/-- The entry check is the only child call during validation. -/
inductive Probe where
  | localResult (ok : Bool)
  | owned (atKey : Word) (len : Nat)
  deriving DecidableEq

def Probe.accepts (m : ReadByte) : Probe → Bool
  | .localResult ok => ok
  | .owned q len => OwnedKey.reference (window m q) len == 0

def inspectEntry (load : Word → Word) (a : Word) (n : Nat) : Probe :=
  if n < 48 then .localResult false else
    let len := (load (a+16)).toNat
    if len = 0 ∨ 16 < len then .localResult false else
      let value := (load (a+40)).toNat
      if 64 < value ∨ n-48 < value then .localResult false
      else .owned (a+24) len

theorem owned_eq {x y : Stream} {len : Nat} (same : ∀ i < len, x i = y i) :
    OwnedKey.reference x len = OwnedKey.reference y len := by
  have iff : OwnedKey.reference x len = 1 ↔ OwnedKey.reference y len = 1 := by
    rw [OwnedKey.reference_one_iff,OwnedKey.reference_one_iff]
    constructor
    · rintro ⟨k,h,l,eq⟩
      exact ⟨k,h,l,fun i hi => (same i hi).symm.trans (eq i hi)⟩
    · rintro ⟨k,h,l,eq⟩
      exact ⟨k,h,l,fun i hi => (same i hi).trans (eq i hi)⟩
  unfold OwnedKey.reference at iff ⊢
  split_ifs at * <;> first | rfl | simp at iff

theorem Item.owned (h : Item m a stop b p n size kind) (view : WordView m load a n)
    {q : Word} {len : Nat} (call : inspectEntry load a size.toNat = .owned q len) :
    q = a+24 ∧ len = (word b (p+16)).toNat ∧ 1 ≤ len ∧ len ≤ 16 ∧
    q.toNat + len ≤ stop.toNat ∧ ∀ i < len, window m q i = Step.key b p i := by
  unfold inspectEntry at call
  split at call
  · contradiction
  next room =>
    have fits : 48 ≤ size.toNat := by omega
    have read : load (a+16) = word b (p+16) := h.read view 16 (by omega) (by decide)
    simp only [read] at call
    split_ifs at call
    cases call
    have bound := h.bounds 40 fits
    rw [BitVec.toNat_add_of_lt (by change a.toNat + 24 < 2^64; omega)]
    exact ⟨rfl,rfl,by omega,by omega,by change a.toNat+24+_ ≤ _; omega,h.key fits (by omega)⟩

theorem Item.entry (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    (inspectEntry load a size.toNat).accepts m = body b p size.toNat 5 := by
  unfold inspectEntry
  rw [body]
  by_cases room : size.toNat < 48
  · simp [room,Probe.accepts,Nat.not_le.mpr room]
  have fits : 48 ≤ size.toNat := by omega
  have kl : load (a+16) = word b (p+16) := h.read view 16 (by omega) (by decide)
  have vl : load (a+40) = word b (p+40) := h.read view 40 fits (by decide)
  simp only [if_neg room,kl,vl,fits,decide_true,Bool.true_and]
  split
  · simp only [Probe.accepts]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true]
    constructor
    · intro hfalse; exact False.elim hfalse
    · intro checks; omega
  split
  · simp only [Probe.accepts]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true]
    constructor
    · intro hfalse; exact False.elim hfalse
    · intro checks; omega
  have small : (word b (p+16)).toNat ≤ 16 := by omega
  rw [Probe.accepts,owned_eq (h.key fits small)]
  simp [small,show 1 ≤ (word b (p+16)).toNat by omega,
    show (word b (p+40)).toNat ≤ 64 by omega,show (word b (p+40)).toNat ≤ size.toNat-48 by omega]

end Discv5.Step
