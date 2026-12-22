import ImportedProofs.Secp256k1Sign.InitBadMappedRISCV64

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

theorem Mounted.cells (m : Mounted s) (q : Addr) (off : Outside cpu q)
    (inRAM : ordinary q) :
    s.mem.cells q = some (cpu.mem.rawPerm q,s.mem.read8 q) := by
  have raw := m.raw q off
  have resident : (cpu.mem.rawPerm q).isSome := by
    change q.toNat < total at inRAM
    simp only [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.rawPerm,if_pos inRAM]
    rfl
  rw [← raw] at resident ⊢
  unfold Arm64.Memory.rawPerm Arm64.Memory.read8 at *
  cases eq : s.mem.cells q with
  | none => rw [eq] at resident; contradiction
  | some v => rfl

theorem Mounted.read (m : Mounted s) (r : Region)
    (fit : r.base.toNat + r.bytes ≤ 4194304)
    (off : r.base.toNat + r.bytes ≤ 917504 ∨ 917608 ≤ r.base.toNat) :
    Readable s.mem r := by
  refine ⟨by unfold Region.Valid; omega,?_⟩
  intro q h
  unfold Region.Contains at h
  have low : q.toNat < total := by unfold total; omega
  have out : Outside cpu q := by
    intro j hj eq
    have same := congrArg BitVec.toNat eq
    change q.toNat = (917504#64 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega)] at same
    omega
  simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,m.cells q out low]
  simp only [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.rawPerm,if_pos low]
  rfl

theorem Mounted.write (m : Mounted s) (r : Region) (fit : r.base.toNat + r.bytes ≤ 1048576) :
    Writable s.mem r := by
  refine ⟨by unfold Region.Valid; omega,?_⟩
  intro q h
  unfold Region.Contains at h
  have low : q.toNat < total := by unfold total; omega
  have small : q.toNat < 1048576 := by omega
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,← m.perm q]
  simp [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.perm,Arm64.Perm.rwx,
    low,small,Nat.not_le.mpr small]

theorem separated (a b : Region)
    (h : a.base.toNat + a.bytes ≤ b.base.toNat ∨ b.base.toNat + b.bytes ≤ a.base.toNat) :
    a.Disjoint b := by
  rintro q ⟨ha,hb⟩
  unfold Region.Contains at ha hb
  omega

end Discv5.Init.RISCV64.Example
