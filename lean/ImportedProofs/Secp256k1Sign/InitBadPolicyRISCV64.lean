import ImportedProofs.Secp256k1Sign.InitBadConstantsRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

variable {s : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.PublicKey.RISCV64 (scope)
open Discv5.Reseed.RISCV64 (SamePermission)

def policy (_ : CPU) : BorrowScope := ⟨fun q => ordinary q ∧ ¬writable q,writable⟩

theorem protect (q : Addr) (inside : ordinary q) : (policy s).protected q := by
  by_cases w : writable q
  · exact Or.inr w
  · exact Or.inl ⟨inside,w⟩

theorem backing {u : RegisterMachine} (perm : SamePermission cpu s) (r : Resident u) :
    Backed flat u s := by
  have initial := backed 2097152 regs (fun q => contents q.toNat)
  refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
  · intro q h
    exact ⟨Nat.lt_of_lt_of_le h (by decide : total ≤ 0x1000000),r q h⟩
  · intro q h; rw [← perm q] at h; exact initial.execute q h
  · intro q h; rw [← perm q] at h; exact initial.load q h
  · intro q h; rw [← perm q] at h; exact initial.write q h

theorem Mounted.grants (m : Mounted s) :
    Crypto.HMACSHA256.RISCV64.ScopedPermissions (policy s) s.mem := by
  have map := backing m.perm (resident cpu)
  refine ⟨fun q h => protect _ (map.load q h),fun q h => protect _ (map.execute q h),?_⟩
  intro q h
  simp only [Bool.and_eq_true] at h
  exact (map.write q h.1).2

theorem Mounted.shared (m : Mounted s) {q : Addr} (h : (scope keyBase s).shared q) :
    (131072 ≤ q.toNat ∧ q.toNat < 131104) ∨ (2120944 ≤ q.toNat ∧ q.toNat < 2132872) := by
  rcases h with input | literal | ⟨i,code⟩
  · rw [m.input_region] at input
    exact Or.inl input
  · change 2132504 ≤ q.toNat ∧ q.toNat < 2132872 at literal
    omega
  · obtain ⟨lo,hi,_⟩ := present i
    change ((imagesAt keyBase).address i).toNat ≤ q.toNat ∧ q.toNat <
      ((imagesAt keyBase).address i).toNat + (byteLength ((imagesAt keyBase).bytes i) + 2) at code
    omega

theorem Mounted.exclusive (m : Mounted s) {q : Addr} (h : (scope keyBase s).exclusive q) :
    916112 ≤ q.toNat ∧ q.toNat < 917745 := by
  rcases h with frame | out
  · rw [m.stack_region] at frame
    change 916112 ≤ q.toNat ∧ q.toNat < 917504 at frame
    omega
  · rw [m.output_region] at out
    change 917712 ≤ q.toNat ∧ q.toNat < 917745 at out
    omega

theorem Mounted.separate (m : Mounted s) (q : Addr) (h : (scope keyBase s).shared q) :
    ¬(scope keyBase s).exclusive q := by
  intro e
  have := m.shared h
  have := m.exclusive e
  omega

theorem Mounted.included (m : Mounted s) (q : Addr) (h : (scope keyBase s).protected q) :
    (policy s).protected q := by
  apply protect
  unfold ordinary total
  rcases h with h | h
  · have := m.shared h; omega
  · have := m.exclusive h; omega

end Discv5.Init.RISCV64.Example
