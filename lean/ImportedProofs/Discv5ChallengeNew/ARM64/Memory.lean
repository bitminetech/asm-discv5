import ImportedProofs.Discv5ChallengeNew.ARM64.Entry
import Proofs.HMACSHA256.RegionSlice
import Proofs.ARM64.ImportedMemoryLocality

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside)
open Discv5.Reseed.ARM64 (read64_eq_of_cells)

set_option maxRecDepth 12000

structure Frame (s : State) (m : Memory) : Prop where
  kept : ∀ p, ¬Written s p → m.cells p = s.mem.cells p
  perm : ∀ p, m.perm p = s.mem.perm p

theorem Frame.refl (s : State) : Frame s s.mem where
  kept _ _ := rfl
  perm _ := rfl

theorem Frame.advance {s : State} {before after : Memory} (h : Frame s before)
    (same : ∀ p, ¬Written s p → after.cells p = before.cells p)
    (perm : ∀ p, after.perm p = before.perm p) : Frame s after where
  kept p outside := (same p outside).trans (h.kept p outside)
  perm p := (perm p).trans (h.perm p)

theorem written_in_exclusive {s : State} {sha p : Word} (h : Written s p) :
    (scope s sha).exclusive p := by
  rcases h with ⟨r, member, inside⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨stackBytes s, by simp, inside⟩
  · refine ⟨slotLoan s, by simp, ?_⟩
    change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 136
    change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 135 at inside
    omega
  · exact ⟨counterBytes s, by simp, inside⟩

theorem Frame.keepsShared {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) {p : Word} (shared : (scope s sha).shared p) :
    m.cells p = s.mem.cells p :=
  frame.kept p fun touched => entry.separated p (written_in_exclusive touched) shared

theorem Frame.keepsRead64 {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) {r : Region} (inside : r ∈ dataRegions s) (n : 8 ≤ r.bytes) :
    m.read64 r.base = s.mem.read64 r.base := by
  apply read64_eq_of_cells
  intro i
  exact frame.keepsShared entry ⟨r,by simp [inside],
    caller_region_contains_offset r (entry.readValid r inside) i.val
      (Nat.lt_of_lt_of_le i.isLt n)⟩

theorem stack_valid {s : State} {sha calls} (entry : Entry s sha calls) : (stackBytes s).Valid :=
  stackRegion_valid s.sp 704 entry.frameAvailable

theorem frame_inside {s : State} {sha calls} (entry : Entry s sha calls)
    {p : Word} (inside : (frameLoan s).Contains p) : (stackBytes s).Contains p := by
  apply regionSlice_inside (stackBytes s) 608 96 (stack_valid entry) (by change 608 + 96 ≤ 704; decide) p
  have same : Crypto.HMACSHA256.regionSlice (stackBytes s) 608 96 = frameLoan s := by
    change (⟨s.sp - 704#64 + 608#64, 96⟩ : Region) = ⟨s.sp - 96#64, 96⟩
    apply congrArg (fun p => (⟨p, 96⟩ : Region))
    bv_omega
  rw [same]
  exact inside

theorem saved_writable {s : State} {sha calls} (entry : Entry s sha calls) :
    ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have valid : (frameLoan s).Valid :=
    stackRegion_valid s.sp 96 (by have := entry.frameAvailable; omega)
  exact caller_region_write s.mem (frameLoan s) valid (fun p h =>
    entry.writes p ⟨stackBytes s, by simp, frame_inside entry h⟩) (8 * i.val) 8
    (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)

theorem readable {s : State} {sha calls} (entry : Entry s sha calls)
    (r : Region) (loan : r ∈ dataRegions s) {n : Nat} (bound : n ≤ r.bytes) :
    s.mem.canRead r.base n = true := by
  have h := caller_region_read s.mem r (entry.readValid r loan)
      (fun p hp => entry.reads p ⟨r, by simp [loan], hp⟩) 0 n (by omega)
  simpa using h

theorem Frame.keepsSharedRead {s : State} {m : Memory} {sha calls} (frame : Frame s m)
    (entry : Entry s sha calls) {r : Region} (loan : r ∈ dataRegions s) {n : Nat}
    (bound : n ≤ r.bytes) : m.canRead r.base n = true := by
  rw [canRead_cells_eq m s.mem r.base n (fun i hi =>
    frame.keepsShared entry ⟨r, by simp [loan],
      caller_region_contains_offset r (entry.readValid r loan) i (Nat.lt_of_lt_of_le hi bound)⟩)]
  exact readable entry r loan bound

end Discv5.ChallengeNew.ARM64
