import Proofs.Discv5DeriveKeysRISCV64Grants

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice)
open Discv5.DeriveKeys.Supplier.RISCV64 (linked routineBound_of_valid Boundary)
open Crypto.Secp256k1.ECDH.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

structure Executable (base : Address) (s : CPU) : Prop where
  code : ∀ i, CodeGrants ((imagesAt base).bytes i) ((imagesAt base).address i) s
  fetch : ∀ i, s.mem.canExec (codeRegion base i).base (codeRegion base i).bytes = true

structure ECDHPlatform (layout : LinkLayout) (s : CPU) : Prop where
  image : ECDHImage layout s
  code : Executable (ecdhBase layout s) s
  link : (s.pc + 0x4c#64).toNat % 2 = 0

variable {layout : LinkLayout} {s u : CPU}

theorem AtECDH.executable (e : AtECDH layout s u) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) : Executable u.pc u := by
  have code : Executable u.pc s := by rw [e.pc]; exact host.code
  exact ⟨fun i => ⟨(code.code i).align, (kept.executable _ _).trans (code.code i).executable⟩,
    fun i => (kept.executable _ _).trans (code.fetch i)⟩

theorem AtECDH.boundary (e : AtECDH layout s u) (host : ECDHPlatform layout s) :
    Boundary u.pc (u.reg 1#5) := by
  have bound := routineBound_of_valid (s := u) (e.region.symm ▸ host.image.valid)
  refine ⟨fun i => (bound i).1,fun i hit => host.image.away ?_⟩
  have h := (bound i).2 _ hit
  rw [e.region, show u.reg 1#5 = _ from e.link] at h
  exact h

private theorem aligned_link (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]

theorem AtECDH.initial (e : AtECDH layout s u)
    (h : Layout s) (g : Grants layout s) (host : ECDHPlatform layout s)
    (kept : Forward s.mem u.mem) : Initial u.pc u := by
  have exe := e.executable host kept
  have bound := e.boundary host
  obtain ⟨read, write, dst, key, peer, code⟩ := e.grants g kept
  obtain ⟨so, sk, sp, ok, op⟩ := e.separated h
  have tab := e.constants host.image
  have stackIn := regionSlice_inside _ 0 1392 h.valid (by change 1392 ≤ 2256; decide)
  have outIn := regionSlice_inside _ 1528 33 h.valid (by change 1528 + 33 ≤ 2256; decide)
  have fits : 0x2758 + 400 ≤ (linked u).bytes := by change 0x2758 + 400 ≤ 0x28e8; decide
  have table := Readable.slice code 0x2758 400 (by decide) fits
  have inside := regionSlice_inside _ _ _ code.extent fits
  have away : (Discv5.DeriveKeys.RISCV64.stack s).Disjoint (Crypto.Secp256k1.ECDH.RISCV64.constants u.pc) := by
    intro p hit
    have mem := inside p hit.2
    rw [e.region] at mem
    exact host.image.apart p ⟨hit.1,mem⟩
  refine ⟨rfl,(e.bounds h).1,(e.bounds h).2,?_,(exe.code .main).align,
    ⟨peer.extent,peer.bytes⟩,peer.aligned,sp,op,⟨key.extent,key.bytes⟩,⟨dst.extent,dst.bytes⟩,
    ⟨read.extent,read.bytes⟩,⟨write.extent,write.bytes⟩,⟨table.extent,table.bytes⟩,table.aligned,
    sk,so,?_,fun p hit => ok p ⟨hit.2,hit.1⟩,?_,tab.order,tab.modulus,?_,tab.one,
    tab.triple,tab.inverseExponent,e.loaded host.image,bound.valid,exe.code,?_⟩
  · rw [show u.reg 1#5 = _ from e.link]
    exact aligned_link _ host.link
  · rw [e.stackSlice]
    exact fun p hit => away p ⟨stackIn p hit.1,hit.2⟩
  · rw [e.outputSlice]
    exact fun p hit => away p ⟨outIn p hit.1,hit.2⟩
  · unfold Crypto.Secp256k1.ECDH.RISCV64.constants
    dsimp only
    rw [tab.inverse]
    rfl
  · have even : (mulBase u.pc).toNat % 2 = 0 := (exe.code (.multiply .main)).align
    refine ⟨fun r => bound.valid (.multiply (.add r)),
      fun r => bound.valid (.multiply (.double r)),aligned_link _ ?_,aligned_link _ ?_⟩ <;>
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

end Discv5.DeriveKeys.RISCV64
