import ImportedProofs.Secp256k1Sign.InitBadLaunchX86_64
import ImportedProofs.Secp256k1Sign.InitBadBackX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def writable (q : Address) :=
  (916232 ≤ q.toNat ∧ q.toNat < 917496) ∨ (917600 ≤ q.toNat ∧ q.toNat < 917633)

def keyAuth : Authority where
  readable q := q.toNat < 4194304
  writable := writable
  executable q := 2121728 ≤ q.toNat ∧ q.toNat < 2131112

def keyScope : BorrowScope where
  shared q := q.toNat < 4194304 ∧ ¬writable q
  exclusive := writable

theorem protected_byte {q : Address} (h : q.toNat < 4194304) : keyScope.protected q := by
  by_cases wr : writable q
  · exact .inr wr
  · exact .inl ⟨h,wr⟩

theorem scoped_auth : Crypto.HMACSHA256.X86_64.ScopedAuthority keyScope keyAuth := by
  refine ⟨fun _ h => protected_byte h,fun _ h => h,?_⟩
  intro q h
  change 2121728 ≤ q.toNat ∧ q.toNat < 2131112 at h
  exact protected_byte (by omega)

theorem read_area (r : Region) (bound : r.base.toNat + r.bytes ≤ 4194304) :
    Readable keyAuth r := by
  refine ⟨by unfold Region.Valid; omega,?_⟩
  intro q hit
  unfold Region.Contains at hit
  exact ⟨canonical_low _ (by omega),show q.toNat < 4194304 by omega⟩

theorem write_area (r : Region) (bound :
    (916232 ≤ r.base.toNat ∧ r.base.toNat + r.bytes ≤ 917496) ∨
    (917600 ≤ r.base.toNat ∧ r.base.toNat + r.bytes ≤ 917633)) :
    Writable keyAuth r := by
  refine ⟨by unfold Region.Valid; omega,?_⟩
  intro q hit
  unfold Region.Contains at hit
  exact ⟨canonical_low _ (by omega),show writable q by unfold writable; omega⟩

theorem separated (a b : Region)
    (h : a.base.toNat + a.bytes ≤ b.base.toNat ∨ b.base.toNat + b.bytes ≤ a.base.toNat) :
    a.Disjoint b := by
  rintro q ⟨ha,hb⟩
  unfold Region.Contains at ha hb
  omega

theorem code_authority (r : Routine) : CodeAuthority ((family keyBase).bytes r)
    ((family keyBase).address r) keyAuth := by
  constructor
  · intro i hi
    obtain ⟨lo,top,_⟩ := present r
    constructor
    · apply canonical_low
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat]
      omega
    · change 2121728 ≤ _ ∧ _ < 2131112
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat]
      omega
  · intro q h
    change 2121728 ≤ q.toNat ∧ q.toNat < 2131112 at h
    change ¬writable q
    unfold writable
    omega

end Discv5.Init.X86_64.Example
