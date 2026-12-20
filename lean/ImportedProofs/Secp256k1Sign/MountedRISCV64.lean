import Proofs.Discv5IDVerifyRISCV64Read
import ImportedProofs.Secp256k1Sign.GeometryRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign (SourceTable work)
open Crypto.Secp256k1.Sign.RISCV64 (Loader SourceReads ScalarContext MacImages frame localBase
  orderPool primePool destination SameImage linkedText halfOrder Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Discv5.Reseed.RISCV64 (KeepsEager)
set_option maxHeartbeats 4100000
set_option maxRecDepth 30000

def literals (base : Addr) : Region := ⟨primePool base,464⟩
def nestedBase (s : CPU) := frameSP s - 1120#64
def residentByte (base p : Addr) : Prop := linkedText base p ∨ (literals base).Contains p

structure ImageMemory (base : Addr) (s t : CPU) : Prop where
  image : ∀ p, residentByte base p → t.mem.read8 p = s.mem.read8 p
  access : ∀ p, residentByte base p ∨ (work (nestedBase s) 992).Contains p →
    t.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → t.mem.isLazyFree p = false)

structure SignImages (s : CPU) (base : Addr) : Prop where
  table : Crypto.P256.PointLoad.ARM64.Readable s.mem (literals base)
  separate : ∀ p, (stack s).Contains p → ¬residentByte base p
  output : (Discv5.IDSign.RISCV64.output s).Disjoint (literals base)
  order : readLimbs s.mem (primePool base + 104#64) = Crypto.Secp256k1.PublicKey.orderWords
  constants : SourceTable s.mem (primePool base)
  half : readLimbs s.mem (primePool base + 432#64) = halfOrder
  read : SourceReads s.mem (primePool base)
  endRead : Readable s.mem (primePool base + 432#64)
  scalar : ∀ t, ImageMemory base s t →
    ScalarContext base (nestedBase s) (primePool base + 104#64) t
  mac : ∀ t, ImageMemory base s t → MacImages (base + destination .mac) (nestedBase s) t

theorem half_address (base : Addr) : base + 0x25f8#64 = primePool base + 432#64 := by
  rw [primePool,BitVec.add_assoc]; rfl

variable {layout : LinkLayout} {base : Addr} {s child : CPU}

theorem ImageMemory.constant (h : ImageMemory base s child) (assets : SignImages s base)
    (k : Nat) (fit : k + 32 ≤ 464) :
    readLimbs child.mem (primePool base + BitVec.ofNat 64 k) =
      readLimbs s.mem (primePool base + BitVec.ofNat 64 k) := by
  have word (n : Nat) (hn : n + 8 ≤ 32) :
      child.mem.read64 (primePool base + BitVec.ofNat 64 k + BitVec.ofNat 64 n) =
      s.mem.read64 (primePool base + BitVec.ofNat 64 k + BitVec.ofNat 64 n) := by
    have read (i : Fin 8) := h.image _ (.inr (caller_region_contains_offset _ assets.table.valid
      (k + n + i.val) (by change k + n + i.val < 464; omega)))
    simp only [literals,BitVec.ofNat_add,← BitVec.add_assoc] at read
    unfold Arm64.Memory.read64
    rw [read ⟨0,by decide⟩,read ⟨1,by decide⟩,read ⟨2,by decide⟩,read ⟨3,by decide⟩,read ⟨4,by decide⟩,read ⟨5,by decide⟩,read ⟨6,by decide⟩,read ⟨7,by decide⟩]
  have start := word 0 (by decide)
  simp only [BitVec.add_zero] at start
  unfold readLimbs
  rw [start,word 8 (by decide),word 16 (by decide),word 24 (by decide)]

namespace Site
variable (h : Site layout s child)
include h

theorem local_address : localBase child = nestedBase s := by rw [localBase,h.sp]; rfl

theorem stable {t : CPU} (assets : SignImages s base) (mem : ImageMemory base s child)
    (same : SameImage child t) : ImageMemory base s t := by
  have low := h.entry.stackSize
  have away (p : Addr) (hp : residentByte base p ∨ (work (nestedBase s) 992).Contains p) :
      104 ≤ (p - (child.reg 2 - 112#64)).toNat := by
    rw [h.sp]
    rcases hp with code | localMem
    · have off : ¬ (stack s).Contains p := fun hit => assets.separate p hit code
      simp only [stack,Crypto.HMACSHA256.stackRegion,Region.Contains] at off
      bv_omega
    · simp only [work,nestedBase,frameSP,Region.Contains] at localMem
      bv_omega
  constructor
  · intro p hp
    exact Eq.trans (by simp only [Arm64.Memory.read8,same p (away p (.inl hp))]) (mem.image p hp)
  · intro p hp
    simpa only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, same p (away p hp)] using mem.access p hp

theorem literal_clear (assets : SignImages s base) (i : Nat) (hi : i < 464) :
    ¬ (frame child).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => assets.separate _ (h.frame_inside _ hit)
    (.inr (caller_region_contains_offset _ assets.table.valid i hi))

theorem constant_grant (eager : KeepsEager s.mem child.mem) (p : Addr)
    (read : Readable s.mem p) : Readable child.mem p := by
  intro i
  exact Discv5.IDVerify.RISCV64.restore_read_with_permissions
    (fun _ _ => h.permissions _) (fun _ _ => eager _) (read i)

theorem loader (assets : SignImages s base) (mem : ImageMemory base s child)
    (eager : KeepsEager s.mem child.mem) : Loader base child := by
  refine ⟨?_,?_,?_,?_,fun i hi => h.literal_clear assets i (by omega),?_,?_,?_,?_,?_⟩
  · rw [h.local_address]
    exact fun t same => assets.scalar t (h.stable assets mem same)
  · rw [h.local_address]
    exact fun t same => assets.mac t (h.stable assets mem same)
  · have eq := mem.constant assets
    exact ⟨(congrArg Crypto.P256.ModAdd.Words.value (eq 176 (by decide))).trans assets.constants.square,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 208 (by decide))).trans assets.constants.x,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 240 (by decide))).trans assets.constants.y,
      (congrArg Crypto.P256.ModAdd.Words.value (eq 40 (by decide))).trans assets.constants.z⟩
  · exact ⟨h.constant_grant eager _ assets.read.square,h.constant_grant eager _ assets.read.x,
      h.constant_grant eager _ assets.read.y,h.constant_grant eager _ assets.read.z⟩
  · intro i hi
    have valid := regionSlice_valid _ 992 1120 h.entry.stackRead.valid (by change 992 + 1120 ≤ 2416; decide)
    rw [← h.frame_window] at valid
    exact Nat.le_trans (by decide : 1000 ≤ 1120)
      (caller_outside_delta _ valid _ (h.literal_clear assets i (by omega)))
  · rw [half_address]
    exact (mem.constant assets 432 (by decide)).trans assets.half
  · intro i hi
    rw [half_address,BitVec.add_assoc,← show BitVec.ofNat 64 432 = 432#64 from rfl,← BitVec.ofNat_add]
    exact h.literal_clear assets _ (by omega)
  · intro i hi hit
    have atPool := caller_region_contains_offset _ assets.table.valid (432 + i)
      (by change 432 + i < 464; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at atPool
    rw [half_address] at hit
    exact assets.separate _ (h.work_inside _ hit) (.inr atPool)
  · rw [half_address]
    exact h.constant_grant eager _ assets.endRead

end Site
end Discv5.IDSign.RISCV64
