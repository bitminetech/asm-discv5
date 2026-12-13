import ImportedProofs.Secp256k1Verify.X86_64.InverseLocal

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parent_trace_length leafTrace)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def scalarCost : Nat := 5 + Crypto.P256.ModMul.X86_64.code.length
def inverseCost : Nat := 5 + Crypto.P256.ModPow.X86_64.stepBound

structure ScalarInputs (s u : Cpu) (r sig hash : Nat) : Prop where
  r : localWord s u 544 = r
  sig : localWord s u 576 = sig
  hash : localWord s u 608 = hash % order
  one : localWord s u 768 = 1
  radix : localWord s u 800 = montgomeryR2

def ScalarInputs.transport {s u t : Cpu} {r sig hash : Nat} (given : ScalarInputs s u r sig hash)
    (same : ∀ off ∈ ([544,576,608,768,800] : List Nat), localWord s t off = localWord s u off) :
    ScalarInputs s t r sig hash :=
  ⟨(same 544 (by simp)).trans given.r, (same 576 (by simp)).trans given.sig,
    (same 608 (by simp)).trans given.hash, (same 768 (by simp)).trans given.one,
    (same 800 (by simp)).trans given.radix⟩

private theorem read_unchanged {s u t : Cpu} {a : Authority} (h : Entry s a)
    (off : Nat) (fit : off + 32 ≤ 888)
    (same : ∀ p, (pointSlot s off 32).Contains p → t.mem.read p = u.mem.read p) :
    localWord s t off = localWord s u off := by
  unfold localWord pointSlot
  have extent : 920 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1808; omega
  rw [read_limbs_of_agreement u.mem t.mem _
    (regionSlice_valid (stack s) (920 + off) 32 h.stackRead.extent extent) (by decide : 32 ≤ 32) same]

theorem LocalResult.keeps {s u t : Cpu} {a : Authority} {site : Site}
    (this : LocalResult s u t site) (h : Entry s a)
    (off : Nat) (fit : off + 32 ≤ 888)
    (separate : off + 32 ≤ site.destination ∨ site.destination + 32 ≤ off) :
    localWord s t off = localWord s u off := by
  have offFit : 920 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1808; omega
  have targetFit : 920 + site.destination + 32 ≤ (stack s).bytes := by change _ ≤ 1808; cases site <;> decide
  apply read_unchanged h off fit
  intro p hit
  apply this.frame p
  · exact fun work => regionSlices_disjoint (stack s) 864 56 (920 + off) 32 h.stackRead.extent
      (by omega) offFit p ⟨work,hit⟩
  · intro changed
    rcases separate with prior | later
    · exact regionSlices_disjoint (stack s) (920 + off) 32 (920 + site.destination) 32 h.stackRead.extent
        (by omega) targetFit p ⟨hit,changed⟩
    · exact regionSlices_disjoint (stack s) (920 + site.destination) 32 (920 + off) 32 h.stackRead.extent
        (by omega) offFit p ⟨changed,hit⟩

theorem InverseResult.keeps {s u t : Cpu} {a : Authority} 
    (this : InverseResult s u t) (h : Entry s a)
    (off : Nat) (fit : off + 32 ≤ 888) (separate : off + 32 ≤ 640 ∨ 672 ≤ off) :
    localWord s t off = localWord s u off := by
  have offFit : 920 + off + 32 ≤ (stack s).bytes := by change _ ≤ 1808; omega
  apply read_unchanged h off fit
  intro p hit
  apply this.frame p
  · exact fun work => regionSlices_disjoint (stack s) 736 184
      (920 + off) 32 h.stackRead.extent (by omega) offFit p ⟨work,hit⟩
  · intro changed
    rcases separate with prior | later
    · exact regionSlices_disjoint (stack s) (920 + off) 32 (920+640) 32 h.stackRead.extent
        (by omega) (by change _ ≤ 1808; decide) p ⟨hit,changed⟩
    · exact regionSlices_disjoint (stack s) (920+640) 32 (920 + off) 32 h.stackRead.extent
        (by omega) offFit p ⟨changed,hit⟩

theorem LocalResult.scalar_frame {s u t : Cpu} {a : Authority} {site : Site}
    (effect : LocalResult s u t site) (h : Entry s a)
    (slot : 640 ≤ site.destination ∧ site.destination + 32 ≤ 768) :
    ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.read p = u.mem.read p := by
  intro p work dest
  apply effect.frame p
  · exact fun hit => work (regionSlice_subset (stack s) 864 56 736 184 h.stackRead.extent
      (by decide) (by decide) (by change _ ≤ 1808; decide) p hit)
  · exact fun hit => dest (regionSlice_subset (stack s) (920 + site.destination) 32 (920 + 640) 128
      h.stackRead.extent (by omega) (by omega) (by change _ ≤ 1808; decide) p hit)

theorem InverseResult.scalar_frame {s u t : Cpu} {a : Authority} 
    (effect : InverseResult s u t) (h : Entry s a) :
    ∀ p, ¬ (inverseWork s).Contains p → ¬ (pointSlot s 640 128).Contains p → t.mem.read p = u.mem.read p := by
  intro p work dest
  exact effect.frame p work (fun hit => dest (regionSlice_subset (stack s) (920 + 640) 32 (920 + 640)
    128 h.stackRead.extent (by decide) (by decide) (by change _ ≤ 1808; decide) p hit))

private theorem leaf_length (u : Cpu) :
    (leafTrace .mul u).length = Crypto.P256.ModMul.X86_64.code.length := by
  have count (ops : List Instr) (s : Cpu) : (Crypto.P256.ModMul.X86_64.observe ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons i rest ih => simp only [Crypto.P256.ModMul.X86_64.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]
  exact count _ _

theorem Site.mul_length (site : Site) (mul : site.child = .mul) (s : Cpu) :
    (site.mulTrace s).length = scalarCost := by
  unfold Site.mulTrace Site.trace scalarCost
  simp only [List.length_append, parent_trace_length, List.length_singleton, leaf_length]
  cases site <;> first | rfl | contradiction

theorem inverse_length (s : Cpu) : (inverseSite.trace s).length + Crypto.P256.ModPow.X86_64.stepBound = inverseCost := by
  simp only [Site.trace, List.length_append, parent_trace_length, List.length_singleton]
  rfl

end Discv5.Imported.Secp256k1Verify.X86_64
