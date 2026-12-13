import ImportedProofs.Secp256k1PointMul.RISCV64.Geometry
import ImportedProofs.Secp256k1PointMul.RISCV64.MemoryView

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Memory Access memoryEvent)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open MemoryView (view restrictMem view_pc view_mem restricted_scope restricted_read8
  restricted_exec restricted_read restricted_write)

private theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op
  case core op => exact MemoryView.step_view scope op s
  case shiftRight => rfl

private theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem fetch_view {I : Type} (images : Images I) (i : I) (scope : BorrowScope) (s : CPU) :
    images.fetch i (view scope s) = images.fetch i s := by
  unfold Images.fetch
  simp only [view_pc, view_mem]
  congr 1
  funext op
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j _
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (s.pc + BitVec.ofNat 64 j)) = _
  rw [restricted_read8]
  rfl

private theorem permitted_lift (scope : BorrowScope) (m : Memory) (a : Access)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope scope m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op
  case core op => exact MemoryView.op_frame scope s op rights p outside
  case shiftRight => rfl

theorem restore_replay {I : Type} {images : Images I} {scope : BorrowScope} {small output : CPU}
    {events : List (List Access)} (path : Replay images small events output)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay images actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out im op rest fetched allowed _ ih =>
    subst small
    rw [accesses_view, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => permitted_lift scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [accesses_view]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans (op_frame scope actual op rights p away)⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
