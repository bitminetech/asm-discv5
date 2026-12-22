import ImportedProofs.Secp256k1Sign.InitBadSegmentsARM64
import ImportedProofs.Secp256k1Sign.InitBadConstantsARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.Secp256k1.PublicKey.ARM64 (constants borrowScope)
open Discv5.Imported.Secp256k1PointMul.ARM64 (view_mem code_view restrictMem restrictPerm)

structure Mounted (s : State) : Prop where
  pc : s.pc = keyBase
  live : s.status = .Running
  stack : s.sp = 917504
  link : s.readReg64 .lr = 2097220
  src : s.readReg64 .x0 = 131072
  dst : s.readReg64 .x1 = 917600
  perm : ∀ q, s.mem.perm q = cpu.mem.perm q
  cells : ∀ q : Address, q.toNat < 917568 ∨ 919760 ≤ q.toNat →
    s.mem.cells q = cpu.mem.cells q

variable {s : State}

theorem Mounted.loaded (m : Mounted s) (r : Image) :
    (imagesAt keyBase r).CodeLoaded (KeyCall.child keyBase s).mem := by
  rw [KeyCall.child,view_mem]
  apply code_view
  · obtain ⟨aligned,lo,hi,stored⟩ := present r
    rw [Arm64.Program.CodeLoaded]
    refine ⟨aligned,by omega,?_⟩
    intro j hj
    let q := (imagesAt keyBase r).base + BitVec.ofNat 64 j
    have loc : q.toNat = (imagesAt keyBase r).base.toNat + j := by
      have jw : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [show q = _ from rfl,BitVec.toNat_add_of_lt (by omega),jw]
    have low : 1048576 ≤ q.toNat := by omega
    have same := m.cells q (by omega)
    change s.mem.read8 q = _ ∧ s.mem.perm q = _ ∧ s.mem.isLazyFree q = false
    rw [Memory.read8,Memory.perm,Memory.isLazyFree,same]
    change contents q.toNat = _ ∧
      some (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩).rwx = some Perm.rx ∧
      (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩).lazyFree = false
    rw [if_pos low,loc]
    exact ⟨stored j hj,rfl,rfl⟩
  · intro j hj
    refine .inl (.inr (.inr ⟨r,?_⟩))
    obtain ⟨_,_,hi,_⟩ := present r
    refine caller_region_contains_offset _ ?_ _ hj
    unfold Crypto.Baseline.Region.Valid
    change (imagesAt keyBase r).base.toNat + (imagesAt keyBase r).code.length ≤ 2^64
    omega

theorem Mounted.constant (m : Mounted s) (q : Address) (hit : (constants keyBase).Contains q) :
    (KeyCall.child keyBase s).mem.cells q = cpu.mem.cells q := by
  have owned : (borrowScope keyBase s).protected q := .inl (.inr (.inl hit))
  change 2128016 ≤ q.toNat ∧ q.toNat < 2128384 at hit
  have hi : 1048576 ≤ q.toNat := by omega
  rw [KeyCall.child,view_mem]
  unfold restrictMem
  simp only [m.cells q (by omega)]
  change (some (some (if 1048576 ≤ q.toNat then Perm.rx else ⟨true,true,false,false,true⟩),
    contents q.toNat)).map _ = _
  rw [if_pos hi]
  simp [restrictPerm,owned,cpu,ram,hi,Perm.rx]

theorem Mounted.back (m : Mounted s) (r : Image) :
    (imagesAt keyBase r).fetch (s.readReg64 .lr) = none := by
  have facts := present r
  obtain ⟨_,lo,hi,_⟩ := facts
  have skip : (imagesAt keyBase r).code.length ≤
      (s.readReg64 .lr - (imagesAt keyBase r).base).toNat := by
    rw [m.link,BitVec.toNat_sub]
    change _ ≤ (2^64 - (imagesAt keyBase r).base.toNat + 2097220) % 2^64
    omega
  unfold Arm64.Program.fetch Arm64.Program.readWordOff
  rw [List.drop_eq_nil_of_le skip]
  split
  · rfl
  · split <;> rfl

end Discv5.Init.ARM64.Example
