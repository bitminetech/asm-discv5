import ImportedProofs.Secp256k1Sign.InitBadStartARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.Secp256k1.PublicKey.ARM64 (input output constants borrowScope)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Discv5.Imported.Secp256k1PointMul.ARM64
  (view_mem view_reg restrict_byte_read restrict_byte_write)
open Crypto.Baseline (Region)

variable {s : State}

theorem can_read {q : Address} (h : s.mem.cells q = cpu.mem.cells q) :
    s.mem.canRead q 1 = true := by
  simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,Memory.isLazyFree,
    Memory.perm,h]
  by_cases lo : 1048576 ≤ q.toNat <;> simp [cpu,ram,lo,Perm.rx,Perm.rwx]

theorem Mounted.read (m : Mounted s) (r : Region) (valid : r.Valid)
    (owns : ∀ q, r.Contains q → (borrowScope keyBase s).protected q)
    (off : r.base.toNat + r.bytes ≤ 917568 ∨ 919760 ≤ r.base.toNat) :
    Readable (KeyCall.child keyBase s).mem r := by
  refine ⟨valid,?_⟩
  intro q hit
  rw [KeyCall.child,view_mem]
  apply restrict_byte_read (owns q hit)
  apply can_read (s := s)
  apply m.cells
  unfold Region.Contains at hit
  omega

theorem Mounted.write (m : Mounted s) (r : Region) (valid : r.Valid)
    (owns : ∀ q, r.Contains q → (borrowScope keyBase s).exclusive q)
    (lo : r.base.toNat + r.bytes ≤ 1048576) :
    Writable (KeyCall.child keyBase s).mem r := by
  refine ⟨valid,?_⟩
  intro q hit
  rw [KeyCall.child,view_mem]
  apply restrict_byte_write (owns q hit)
  have small : ¬ 1048576 ≤ q.toNat := by unfold Region.Contains at hit; omega
  simp only [Memory.canWrite,Memory.allPerm,m.perm]
  simp [cpu,ram,Memory.perm,small,Perm.rwx]

theorem separated (a b : Region)
    (h : a.base.toNat + a.bytes ≤ b.base.toNat ∨ b.base.toNat + b.bytes ≤ a.base.toNat) :
    a.Disjoint b := by
  rintro q ⟨ha,hb⟩
  unfold Region.Contains at ha hb
  omega

end Discv5.Init.ARM64.Example
