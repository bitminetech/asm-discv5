import ImportedProofs.Secp256k1Verify.RISCV64.InverseLocal

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (nativeFieldCode)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def scalarCost : Nat := 5 + Crypto.P256.ModMul.RISCV64.program.length
def inverseCost : Nat := 6 + Crypto.P256.ModPow.RISCV64.verifyStepBound

structure ScalarInputs (s u : CPU) (r sig hash : Nat) : Prop where
  r : localWord s u 544 = r
  sig : localWord s u 576 = sig
  hash : localWord s u 608 = hash % order
  one : localWord s u 768 = 1
  radix : localWord s u 800 = montgomeryR2

def ScalarInputs.transport {s u t : CPU} {r sig hash : Nat} (given : ScalarInputs s u r sig hash)
    (same : ∀ off ∈ ([544,576,608,768,800] : List Nat), localWord s t off = localWord s u off) :
    ScalarInputs s t r sig hash :=
  ⟨(same 544 (by simp)).trans given.r, (same 576 (by simp)).trans given.sig,
    (same 608 (by simp)).trans given.hash, (same 768 (by simp)).trans given.one,
    (same 800 (by simp)).trans given.radix⟩

private theorem read_unchanged {s u t : CPU} (h : Entry s)
    (off : Nat) (fit : off + 32 ≤ 944)
    (same : ∀ p, (pointSlot s off 32).Contains p → t.mem.cells p = u.mem.cells p) :
    localWord s t off = localWord s u off := by
  unfold localWord pointSlot
  have extent : 992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  rw [read_limbs_of_agreement u.mem t.mem _
    (regionSlice_valid (stack s) (992 + off) 32 h.stackRead.extent extent) (by decide : 32 ≤ 32) same]

theorem LocalResult.keeps {s u t : CPU} {site : Site}
    (this : LocalResult s u t site) (h : Entry s)
    (off : Nat) (fit : off + 32 ≤ 944)
    (separate : off + 32 ≤ site.destination ∨ site.destination + 32 ≤ off) :
    localWord s t off = localWord s u off := by
  have offFit : 992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  have targetFit : 992 + site.destination + 32 ≤ (stack s).bytes := by change _ ≤ 1936; cases site <;> decide
  apply read_unchanged h off fit
  intro p hit
  apply this.frame p
  · exact fun work => regionSlices_disjoint (stack s) 960 32 (992 + off) 32 h.stackRead.extent
      (by omega) offFit p ⟨work,hit⟩
  · intro changed
    rcases separate with prior | later
    · exact regionSlices_disjoint (stack s) (992 + off) 32 (992 + site.destination) 32 h.stackRead.extent
        (by omega) targetFit p ⟨hit,changed⟩
    · exact regionSlices_disjoint (stack s) (992 + site.destination) 32 (992 + off) 32 h.stackRead.extent
        (by omega) offFit p ⟨changed,hit⟩

theorem InverseResult.keeps {s u t : CPU} 
    (this : InverseResult s u t) (h : Entry s)
    (off : Nat) (fit : off + 32 ≤ 944) (separate : off + 32 ≤ 640 ∨ 672 ≤ off) :
    localWord s t off = localWord s u off := by
  have offFit : 992 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1936; omega
  apply read_unchanged h off fit
  intro p hit
  apply this.frame p
  · exact fun work => regionSlices_disjoint (stack s) 784 208
      (992 + off) 32 h.stackRead.extent (by omega) offFit p ⟨work,hit⟩
  · intro changed
    rcases separate with prior | later
    · exact regionSlices_disjoint (stack s) (992 + off) 32 (992+640) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1936; decide) p ⟨hit,changed⟩
    · exact regionSlices_disjoint (stack s) (992+640) 32 (992 + off) 32 h.stackRead.extent
        (by omega) offFit p ⟨changed,hit⟩

theorem LocalResult.scalar_frame {s u t : CPU} {site : Site}
    (effect : LocalResult s u t site) (h : Entry s)
    (slot : 640 ≤ site.destination ∧ site.destination + 32 ≤ 768) :
    ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p := by
  intro p work dest
  apply effect.frame p
  · exact fun hit => work (regionSlice_subset (stack s) 960 32 784 208 h.stackRead.extent
      (by decide) (by decide) (by change _ ≤ 1936; decide) p hit)
  · exact fun hit => dest (regionSlice_subset (stack s) (992 + site.destination) 32 (992 + 640) 128
      h.stackRead.extent (by omega) (by omega) (by change _ ≤ 1936; decide) p hit)

theorem InverseResult.scalar_frame {s u t : CPU} 
    (effect : InverseResult s u t) (h : Entry s) :
    ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.cells p = u.mem.cells p := by
  intro p work dest
  exact effect.frame p work (fun hit => dest (regionSlice_subset (stack s) (992 + 640) 32 (992 + 640)
    128 h.stackRead.extent (by decide) (by decide) (by change _ ≤ 1936; decide) p hit))

private theorem obs_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [observations, List.length_cons, ih]

theorem Site.mul_length (site : Site) (mul : site.child = .mul) (s : CPU) :
    (site.mulTrace s).length = scalarCost := by
  simp only [Site.mulTrace, List.length_append, obs_length, scalarCost]
  cases site <;> first | rfl | contradiction

theorem inverse_length (s : CPU) :
    (observations inverseSite.path s).length + Crypto.P256.ModPow.RISCV64.verifyStepBound = inverseCost := by
  rw [obs_length]
  rfl

end Discv5.Imported.Secp256k1Verify.RISCV64
