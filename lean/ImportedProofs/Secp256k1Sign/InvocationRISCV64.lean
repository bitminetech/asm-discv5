import ImportedProofs.Secp256k1Sign.MountedRISCV64

namespace Discv5.IDSign.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign (Clear)
open Crypto.Secp256k1.Sign.RISCV64 (Initial Front Invocation frame orderPool primePool ImagesLoaded)
open Discv5.Reseed.RISCV64 (KeepsEager)
set_option maxHeartbeats 4400000
set_option maxRecDepth 30000

theorem order_slice (base : Addr) : orderPool base = regionSlice (literals base) 104 32 := by
  simp only [orderPool, regionSlice, literals, primePool, BitVec.add_assoc]
  rfl

theorem SignImages.clear {s base} (assets : SignImages s base)
    (valid : (Discv5.IDSign.RISCV64.output s).Valid) (k : Nat) (fit : k + 32 ≤ 464) :
    Clear (primePool base + BitVec.ofNat 64 k) (s.reg 14) := by
  intro i
  have inside := caller_region_contains_offset _ assets.table.valid (k + i.val)
    (by change k + i.val < 464; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
  have far := caller_outside_delta _ valid _ (fun hit => assets.output _ ⟨hit,inside⟩)
  exact Nat.le_trans (by decide : 32 ≤ 64) far

namespace Site
variable {layout : LinkLayout} {s child : CPU}
variable (h : Site layout s child)
include h

theorem read (eager : KeepsEager s.mem child.mem) (p : Addr) (allowed : s.mem.canRead p 1 = true) :
    child.mem.canRead p 1 = true := by
  have visible : (s.mem.perm p).r = true ∧ s.mem.isLazyFree p = false := by
    simpa [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree] using allowed
  simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    ← h.permissions p,visible.1,eager p visible.2]

theorem write (p : Addr) (allowed : s.mem.canWrite p 1 = true) : child.mem.canWrite p 1 = true := by
  simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,← h.permissions p] using allowed

theorem initial (assets : SignImages s (signAddress layout))
    (mem : ImageMemory (signAddress layout) s child) (eager : KeepsEager s.mem child.mem) :
    Initial (signAddress layout) child := by
  have frameValid : (frame child).Valid := by
    rw [h.frame_window]
    exact regionSlice_valid _ _ _ h.entry.stackRead.valid (by change 992 + 1120 ≤ 2416; decide)
  have table : (orderPool (signAddress layout)).Valid := by
    rw [order_slice]
    exact regionSlice_valid _ _ _ assets.table.valid (by change 104 + 32 ≤ 464; decide)
  have sub (p : Addr) (hp : (orderPool (signAddress layout)).Contains p) :
      (literals (signAddress layout)).Contains p := by
    rw [order_slice] at hp
    exact regionSlice_inside _ 104 32 assets.table.valid (by change 104 + 32 ≤ 464; decide) p hp
  refine ⟨h.start,⟨frameValid,fun p hp => h.read eager _ (h.entry.stackRead.read p (h.frame_inside p hp))⟩,
    ⟨frameValid,fun p hp => h.write _ (h.entry.stackWrite.write p (h.frame_inside p hp))⟩,?_,
    ⟨table, fun p hp => h.read eager _ (assets.table.read p (sub p hp))⟩,?_,?_,?_,?_⟩
  · rw [h.key_eq]
    exact ⟨h.entry.keyRead.valid,fun p hp => h.read eager _ (h.entry.keyRead.read p hp)⟩
  · rw [h.key_eq]; exact h.frame_inside.away h.entry.keySeparate
  · exact fun p hp => assets.separate p (h.frame_inside p hp.1) (.inr (sub p hp.2))
  · rw [order_slice]
    exact (mem.constant assets 104 (by decide)).trans assets.order
  · rw [h.link]; cases layout <;> decide +kernel

theorem front (assets : SignImages s (signAddress layout))
    (mem : ImageMemory (signAddress layout) s child) (eager : KeepsEager s.mem child.mem) :
    Front (signAddress layout) child := by
  have context := (assets.scalar child mem).point
  refine ⟨h.initial assets mem eager,⟨context.code,context.exec,?_,?_⟩,h.caller⟩
  · have align := h.aligned
    have low := h.caller.stack
    change (child.reg 2 - 1120#64).toNat % 8 = 0
    bv_omega
  · cases layout <;> decide +kernel

theorem invocation (assets : SignImages s (signAddress layout))
    (mem : ImageMemory (signAddress layout) s child) (eager : KeepsEager s.mem child.mem) :
    Invocation (signAddress layout) child := by
  refine ⟨h.front assets mem eager,h.loader assets mem eager,⟨h.digest_valid,?_⟩,?_,h.area,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun p hp => h.read eager _ (h.entry.stackRead.read p (h.digest_inside p hp))
  · rw [h.output_eq]
    exact ⟨h.entry.outputWrite.valid,fun p hp => h.write _ (h.entry.outputWrite.write p hp)⟩
  · rw [h.destination]; exact assets.clear h.entry.outputWrite.valid 104 (by decide)
  · rw [h.destination,half_address]; exact assets.clear h.entry.outputWrite.valid 432 (by decide)
  · rw [h.key]; exact h.entry.keyAligned
  · rw [h.hash,frameSP]
    have low := h.entry.stackSize
    have align := h.entry.alignment
    bv_omega
  · rw [h.destination]; exact h.entry.outputAligned
  · rw [h.key_eq,h.output_eq]; exact h.entry.apart
  · rw [h.output_eq]; exact h.digest_inside.away h.entry.outputSeparate
  · rw [h.key_eq]; exact h.work_inside.away h.entry.keySeparate
  · rw [h.work_window,h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ h.entry.stackRead.valid
      (by decide) (by change 2384 + 32 ≤ 2416; decide)

omit h in
theorem images {base : Addr} (assets : SignImages s base) (mem : ImageMemory base s child) :
    ImagesLoaded base child := by
  have c := (assets.scalar child mem).point
  exact ⟨c.code,c.mul.loaded,c.affine.code⟩

end Site
end Discv5.IDSign.RISCV64
