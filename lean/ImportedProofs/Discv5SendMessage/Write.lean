import ImportedProofs.Discv5SendMessage.Dispatch

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes HeaderStore Descriptor)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def WordAt (a : Address) (q : Address) := ∃ k < 8, q = a + BitVec.ofNat 64 k

def Changes (held : Address → Prop) (m n : Memory) (writes : Address → Prop) : Prop :=
  ∀ a, held a → ¬writes a → n.read8 a = m.read8 a

structure WordEffect (held : Address → Prop) (m n : Memory) (a value : Address) : Prop where
  valueAt : n.read64 a = value
  frame : Changes held m n (WordAt a)

variable {held : Address → Prop} {m n u t : Memory} {a x : Address}
  {one two three : Address → Prop}

theorem Changes.refl (held : Address → Prop) (m : Memory) (one : Address → Prop) :
    Changes held m m one := fun _ _ _ => rfl

theorem Changes.widen (step : Changes held m n one) (subset : ∀ q, one q → two q) :
    Changes held m n two :=
  fun q h outside => step q h (fun w => outside (subset q w))

theorem Changes.trans (first : Changes held m n one) (second : Changes held n t one) :
    Changes held m t one :=
  fun q h outside => (second q h outside).trans (first q h outside)

theorem Changes.agree (run : Changes held m n one) {r : Region} (valid : r.Valid)
    (inside : ∀ q, r.Contains q → held q) (free : ∀ q, r.Contains q → ¬one q) :
    SameBytes m n r := ⟨valid,fun q h => run q (inside q h) (free q h)⟩

theorem WordEffect.footprint (step : WordEffect held m n a x) {r : Region}
    (inside : Layout.WordIn r a) : Changes held m n r.Contains :=
  step.frame.widen (by rintro q ⟨k,hk,rfl⟩; exact inside k hk)

def HeaderAt (b : Address) (q : Address) : Prop :=
  ∃ k < 3, WordAt (b + BitVec.ofNat 64 (8*k)) q

theorem WordEffect.header {b : Address} {k : Nat} (index : k < 3)
    (step : WordEffect held m n (b + BitVec.ofNat 64 (8*k)) x)
    (grant : ∀ q, HeaderAt b q → held q) :
    HeaderStore m n b k x ∧ Changes held m n (HeaderAt b) := by
  refine ⟨HeaderStore.of_bytes index step.valueAt ?_,
    step.frame.widen (fun _ w => ⟨k,index,w⟩)⟩
  intro j hj c hc eq
  apply step.frame _ (grant _ ⟨j,hj,c,hc,rfl⟩)
  rintro ⟨z,hz,same⟩
  exact eq z hz same

structure HeaderEffect (held : Address → Prop) (m t : Memory) (b : Address) (cap count : Nat) : Prop where
  data : Descriptor t b cap count
  frame : Changes held m t (HeaderAt b)

theorem header_effect {b : Address} {cap count : Nat}
    (grant : ∀ q, HeaderAt b q → held q)
    (first : WordEffect held m n (b+16) (BitVec.ofNat 64 count))
    (second : WordEffect held n u (b+0) (BitVec.ofNat 64 cap))
    (third : WordEffect held u t (b+8) 24) :
    HeaderEffect held m t b cap count := by
  have h := WordEffect.header (k := 2) (b := b) (by decide) first grant
  have c := WordEffect.header (k := 0) (b := b) (by decide) second grant
  have o := WordEffect.header (k := 1) (b := b) (by decide) third grant
  exact ⟨PacketEncode.initial_descriptor h.1 c.1 o.1,h.2.trans (c.2.trans o.2)⟩

theorem header_inside {r : Region} (valid : r.Valid) (room : 24 ≤ r.bytes) :
    ∀ q, HeaderAt r.base q → r.Contains q := by
  rintro _ ⟨k,hk,j,hj,rfl⟩
  exact Layout.word_offset valid (off := 8*k) (by omega) j hj

end Discv5.SendMessage
