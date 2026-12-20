import ImportedProofs.Secp256k1Sign.RecordSignSpace
import ImportedProofs.Secp256k1Sign.RecordUpdate
import Proofs.P256PointLoad.WordMemory
import Proofs.Secp256k1Sign.ConstantSlots

namespace Discv5.RecordBuild
open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign (SourceTable)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 36000
set_option maxHeartbeats 2000000

/-- The low end covers callee frames. The high end includes the caller's
    register saves, with the RISC-V saves accounted for in the low end. -/
def storage (work : Address) (below above : Nat) (q : Address) : Prop :=
  (stackRegion work below).Contains q ∨ Within work (2112 + above) q

abbrev Stable (work : Address) (below above : Nat) := Update (storage work below above)

variable {work state pool : Address} {below above : Nat} {m n : Arm64.Memory} {link : Bool}

theorem storage_slice (h : SignSpace state work below) (k : Nat) (hk : k ≤ below) (q : Address)
    (hit : (q - (work - BitVec.ofNat 64 k)).toNat < k) : storage work below above q := by
  left
  have inside : below ≤ work.toNat := h.available
  have bound : k < 2^64 := by have := work.isLt;omega
  have lower := BitVec.toNat_sub_of_le (x := work) (y := BitVec.ofNat 64 k)
    (by change (BitVec.ofNat 64 k).toNat ≤ work.toNat;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound];omega)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at lower
  have lim : below < 2^64 := by have := work.isLt;omega
  simp only [stackRegion,Region.Contains,BitVec.toNat_sub_of_le
    (show (BitVec.ofNat 64 below).toNat ≤ work.toNat by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim];exact inside),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
  rw [BitVec.toNat_sub,lower] at hit
  have qlim := q.isLt
  have wlim := work.isLt
  omega

theorem widen_local (h : LocalWrite work link m n) (room : SignSpace state work below)
    (slot : link = true → 8 ≤ below) : Stable work below above m n := by
  apply h.extend
  rintro q (⟨i,hi,rfl⟩ | ⟨yes,i,hi,rfl⟩)
  · exact .inr ⟨i,by omega,rfl⟩
  · apply storage_slice room 8 (slot yes)
    rw [show BitVec.ofNat 64 8 = (8 : Address) from rfl]
    bv_omega

structure TableKept (pool : Address) (m n : Arm64.Memory) : Prop where
  valid : (⟨pool,464⟩ : Region).Valid
  cells : ∀ q, (⟨pool,464⟩ : Region).Contains q → n.cells q = m.cells q

theorem TableKept.word (h : TableKept pool m n) (k : Nat) (fit : k + 32 ≤ 464) :
    readLimbs n (pool + BitVec.ofNat 64 k) = readLimbs m (pool + BitVec.ofNat 64 k) :=
  read_limbs_on h.valid h.cells k fit

theorem TableKept.source (h : TableKept pool m n) (consts : SourceTable m pool) : SourceTable n pool :=
  ⟨(congrArg Crypto.P256.ModAdd.Words.value (h.word 176 (by decide))).trans consts.square,
   (congrArg Crypto.P256.ModAdd.Words.value (h.word 208 (by decide))).trans consts.x,
   (congrArg Crypto.P256.ModAdd.Words.value (h.word 240 (by decide))).trans consts.y,
   (congrArg Crypto.P256.ModAdd.Words.value (h.word 40 (by decide))).trans consts.z⟩

end Discv5.RecordBuild
