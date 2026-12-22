import ImportedProofs.Secp256k1Sign.StepDepth
import ImportedProofs.Secp256k1Sign.StepLoans

namespace Discv5.Step

open Crypto.Baseline (BorrowScope)

structure Extent where
  first : Nat
  count : Nat

def Extent.endAt (r : Extent) := r.first + r.count

def Extent.good (r : Extent) := r.endAt ≤ 2^64 ∧ r.first % 8 = 0

def Extent.holds (r : Extent) (q : Word) := r.first ≤ q.toNat ∧ q.toNat < r.endAt

def Extent.apart (a b : Extent) := a.endAt ≤ b.first ∨ b.endAt ≤ a.first

theorem Extent.apart.exclude {a b : Extent} (h : a.apart b) {q : Word}
    (hit : a.holds q) (other : b.holds q) : False := by
  unfold apart at h
  unfold holds at hit other
  omega

theorem Extent.byte {a : Extent} (h : a.good) {q : Word} {k n : Nat}
    (start : a.first ≤ q.toNat) (fit : q.toNat + n ≤ a.endAt)
    (hk : k < n) : a.holds (q + BitVec.ofNat 64 k) := by
  have := h.1
  unfold holds
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show q.toNat + k < 2^64 by omega)]
  omega

structure Storage where
  state : Extent
  tick : Extent
  events : Extent
  scratch : Extent
  actions : Extent
  stack : Extent
  text : Extent

def Storage.scope (g : Storage) : BorrowScope where
  shared q := g.tick.holds q ∨ g.events.holds q ∨ g.text.holds q
  exclusive q := g.state.holds q ∨ g.scratch.holds q ∨ g.actions.holds q ∨ g.stack.holds q

def Storage.good (g : Storage) :=
  g.state.good ∧ g.tick.good ∧ g.events.good ∧ g.scratch.good ∧ g.actions.good ∧ g.stack.good ∧
    g.text.endAt ≤ 2^64 ∧ g.scratch.count ≥ 8 ∧ g.actions.count ≥ 24 ∧ g.events.count ≥ 24

def Storage.separated (g : Storage) :=
  [g.state,g.scratch,g.actions,g.stack,g.tick,g.events,g.text].Pairwise Extent.apart

theorem Storage.disjoint {g : Storage} (h : g.separated) (q : Word)
    (s : g.scope.shared q) (x : g.scope.exclusive q) : False := by
  simp [separated,List.pairwise_cons] at h
  rcases s with s | s | s <;> rcases x with x | x | x | x <;>
    exact Extent.apart.exclude (by grind) x s

theorem Storage.write {g : Storage} (a : Extent) (ok : a.good)
    (owned : ∀ q, a.holds q → g.scope.exclusive q)
    {addr : Word} {n : Nat} (lo : a.first ≤ addr.toNat) (hi : addr.toNat+n ≤ a.endAt) :
    SpanLoan g.scope true addr n :=
  fun _ hk => owned _ (a.byte ok lo hi hk)

theorem Storage.read {g : Storage} (a : Extent) (ok : a.good)
    (owned : ∀ q, a.holds q → g.scope.shared q)
    {addr : Word} {n : Nat} (lo : a.first ≤ addr.toNat) (hi : addr.toNat+n ≤ a.endAt) :
    SpanLoan g.scope false addr n :=
  fun _ hk => Or.inl (owned _ (a.byte ok lo hi hk))

end Discv5.Step
