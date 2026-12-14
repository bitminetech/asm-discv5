import ImportedProofs.Discv5ENRDecode.ARM64MemoryLoan

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Public bytes may be shared or initially present in a writable buffer
    (the scratch size). Other writable bytes must be initialized by the call. -/
structure ViewPlan where
  scope : BorrowScope
  visible : BitVec 64 → Prop
  fetch : BitVec 64 → Prop
  covered : ∀ p, visible p → scope.protected p

namespace ViewPlan

open Classical

noncomputable def project (v : ViewPlan) (m : Memory) : Memory :=
  ⟨fun p => some (some {
      r := decide (v.visible p ∨ v.scope.exclusive p)
      w := decide (v.scope.exclusive p)
      x := decide (v.visible p ∧ v.fetch p)
      lazyFree := decide (¬ v.visible p) },
    if v.visible p then m.read8 p else 0#8)⟩

variable (v : ViewPlan) (m : Memory) (p : BitVec 64)

theorem read : ((v.project m).perm p).r = true ↔ v.visible p ∨ v.scope.exclusive p := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem execute : ((v.project m).perm p).x = true ↔ v.visible p ∧ v.fetch p := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem write : ((v.project m).perm p).w = true ↔ v.scope.exclusive p := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

theorem ready : (v.project m).isLazyFree p = false ↔ v.visible p := by
  change decide (¬ v.visible p) = false ↔ _
  simp

theorem byte (present : v.visible p) : (v.project m).read8 p = m.read8 p := by
  change (if v.visible p then m.read8 p else 0#8) = _
  exact if_pos present

theorem permissions : ScopedPermissions v.scope (v.project m) := by
  constructor
  · intro a r
    exact ((v.read m a).mp r).elim (v.covered a) Or.inr
  · intro a x
    exact v.covered a ((v.execute m a).mp x).1
  · intro a w
    exact (v.write m a).mp (Bool.and_eq_true_iff.mp w).1

/-- Requirements on the actual memory concern only the declared bytes.
    No initial value or eagerness is required of hidden scratch or stack. -/
structure Grants (plan : ViewPlan) (actual : Memory) : Prop where
  data : ∀ a, plan.visible a → (actual.perm a).r = true ∧ actual.isLazyFree a = false
  writable : ∀ a, plan.scope.exclusive a →
    (actual.perm a).r = true ∧ ((actual.perm a).w && !(actual.perm a).x) = true
  code : ∀ a, plan.visible a → plan.fetch a → (actual.perm a).x = true

theorem loan (grants : v.Grants m) : MemoryLoan v.scope (v.project m) m := by
  constructor
  · intro a _ r
    exact ((v.read m a).mp r).elim (fun h => (grants.data a h).1) (fun h => (grants.writable a h).1)
  · intro a _ w
    exact (grants.writable a ((v.write m a).mp (Bool.and_eq_true_iff.mp w).1)).2
  · intro a _ x
    obtain ⟨data, fetch⟩ := (v.execute m a).mp x
    exact ⟨grants.code a data fetch, v.byte m a data⟩
  · intro a _ r
    have data := (v.ready m a).mp r
    exact ⟨(grants.data a data).2, v.byte m a data⟩

theorem independent {other : Memory} (same : ∀ a, v.visible a → m.read8 a = other.read8 a) :
    v.project m = v.project other := by
  unfold project
  congr 1
  funext a
  by_cases h : v.visible a
  · simp only [if_pos h, same a h]
  · simp only [if_neg h]

end ViewPlan

end Discv5.ENRDecode.ARM64
