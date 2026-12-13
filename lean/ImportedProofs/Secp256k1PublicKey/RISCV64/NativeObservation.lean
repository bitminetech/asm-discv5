import ImportedProofs.Secp256k1PublicKey.RISCV64.MemoryProgress
import ImportedProofs.Discv5ReseedRISCV64.Trace

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Baseline (BorrowScope Region CallAccess AccessEvent)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64 (nativeObservation fetchGranules)

def nativeAccess (group : List Access) : List AccessEvent := (group.flatMap nativeObservation).map memoryEvent

private theorem smaller_exec {s : CPU} (limit : s.mem.canExec s.pc 4 = true) (i n : Nat) (fit : i + n ≤ 4) :
    s.mem.canExec (s.pc + BitVec.ofNat 64 i) n = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp limit (i+j) (by omega)

private theorem fetch_granted {s : CPU} {width : Nat} (even : s.pc.toNat % 2 = 0)
    (limit : s.mem.canExec s.pc 4 = true) {a : Access} (seen : a ∈ fetchGranules s.pc width) :
    a.permitted s.mem = true := by
  unfold fetchGranules at seen
  have low := smaller_exec limit 0 2 (by decide)
  rw [BitVec.add_zero] at low
  have high := smaller_exec limit 2 2 (by decide)
  split at seen
  · rw [List.mem_singleton.mp seen]
    simp [Access.permitted, even, limit]
  · split at seen
    · rw [List.mem_singleton.mp seen]
      simp [Access.permitted, even, low]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · simp [Access.permitted, even, low]
      · simp [Access.permitted, even, high]

theorem WrapperCertified.borrowed {base : Addr} {s : CPU} {ops : List Op} {scope : BorrowScope}
    (h : WrapperCertified base s ops) (rights : ScopedPermissions scope s.mem) :
    ∀ group ∈ (wrapperTrace ops s).map Prod.snd, ∀ e ∈ nativeAccess group, CallAccess scope e := by
  induction ops generalizing s with
  | nil => simp [wrapperTrace]
  | cons op tail ih =>
    intro group seen e hit
    rcases List.mem_cons.mp seen with rfl | prior
    · obtain ⟨a, listed, rfl⟩ := List.mem_map.mp hit
      obtain ⟨reported, member, actual⟩ := List.mem_flatMap.mp listed
      have granted := List.all_eq_true.mp h.1.allowed _ member
      cases reported with
      | read | write =>
        rw [List.mem_singleton.mp actual]
        exact permitted_access_borrow rights _ granted
      | fetch p width =>
        have same : p = s.pc ∧ width = op.width := by
          cases op with
          | core k => exact Secp256k1PointAffine.RISCV64.only_fetch member
          | orImmediate rd rs imm => exact Access.fetch.inj (List.mem_singleton.mp member)
        obtain ⟨rfl,rfl⟩ := same
        exact permitted_access_borrow rights a (fetch_granted h.1.even h.1.executable actual)
    · exact ih h.2 (rights.preserved (op_permissions op s)) group prior e hit

private theorem wrapper_fetch_address {link : Addr} {s : CPU} {ops : List Op} :
    ∀ pair ∈ wrapperTrace ops s, ∀ n, pair.2.head? = some (.fetch link n) → pair.1 = link := by
  induction ops generalizing s with
  | nil => simp [wrapperTrace]
  | cons op tail ih =>
    intro pair visit n observed
    rcases List.mem_cons.mp visit with rfl | prior
    · rw [op_fetch_head, List.head?_cons] at observed
      exact (Access.fetch.inj (Option.some.inj observed)).1
    · exact ih pair prior n observed

theorem WrapperCertified.first_fetch {base link : Addr} {s : CPU} {ops : List Op}
    (h : WrapperCertified base s ops) (valid : (wrapperText base).Valid)
    (outside : ¬(wrapperText base).Contains link) :
    ∀ step ∈ (wrapperTrace ops s).map Prod.snd, ∀ n, step.head? ≠ some (.fetch link n) := by
  intro step hit n early
  obtain ⟨pair,seen,rfl⟩ := List.mem_map.mp hit
  exact h.first_return valid outside _ seen (wrapper_fetch_address _ seen _ early)

def paddedImage {I : Type} (f : Images I) (i : I) : Region :=
  ⟨f.address i, byteLength (f.bytes i) + 2⟩

theorem replay_first_fetch {I : Type} {f : Images I} {s t : CPU} {events : List (List Access)} {link : Addr}
    (run : Replay f s events t) (extent : ∀ i, (paddedImage f i).Valid)
    (apart : ∀ i, ¬(paddedImage f i).Contains link) :
    ∀ group ∈ events, ∀ n, group.head? ≠ some (.fetch link n) := by
  induction run with
  | nil => simp
  | @step s t i op tail fetched allowed rest ih =>
    intro group hit n early
    rcases List.mem_cons.mp hit with rfl | occurs
    · rw [Crypto.RISCV64.Linked.fetch_head, List.head?_cons] at early
      have eq := (Access.fetch.inj (Option.some.inj early)).1
      unfold Images.fetch at fetched
      obtain ⟨decoded, native, _⟩ := Option.bind_eq_some_iff.mp fetched
      have fit := f.decode_extent native
      apply apart i
      rw [← eq, show s.pc = f.address i + BitVec.ofNat 64 (s.pc - f.address i).toNat by
        rw [BitVec.ofNat_toNat]
        bv_omega]
      exact caller_region_contains_offset _ (extent i) _
        (by change _ < byteLength (f.bytes i) + 2; omega)
    · exact ih _ occurs _ early

end Discv5.Imported.Secp256k1PublicKey.RISCV64
