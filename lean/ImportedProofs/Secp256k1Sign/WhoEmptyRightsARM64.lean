import ImportedProofs.Secp256k1Sign.WhoEmptyOpenARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

open Discv5.OnWhoareyou.Empty (input code)
open Discv5.RecordBuild.Change (covers)

theorem high (q : Address) (h : textByte cpu q) : code q := by
  obtain ⟨j,hj,rfl⟩ := h
  change j < 584 at hj
  change 1048576 ≤ (2097152#64 + BitVec.ofNat 64 j).toNat
  rw [index (by omega)]
  omega

theorem access : TextAccess .linuxNode cpu (input .arm64) Empty.code := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,high,image⟩
  · intro q h
    have hi := high q h
    refine ⟨?_,Empty.beyond hi (by decide +kernel),?_,Empty.beyond hi (by decide +kernel)⟩
    · change 1048576 ≤ q.toNat at hi
      change 96 ≤ (q - 917504#64).toNat
      rw [BitVec.toNat_sub_of_le (by change 917504 ≤ q.toNat; omega)]
      change 96 ≤ q.toNat - 917504
      omega
    · exact fun b => (Nat.not_lt_of_ge (show 526336 ≤ q.toNat from
        Nat.le_trans (by decide : 526336 ≤ 1048576) hi)) (low q (.inl b))
  · intro q h b
    change (RequestFind.ARM64.stack entered).Contains q at b
    rw [RequestFind.ARM64.stack,shape.2.2.1] at b
    exact (Nat.not_lt_of_ge (high q h)) (lt_of_lt_of_le b.2 (by decide +kernel))
  · exact fun q h => Empty.beyond (high q h) (by decide +kernel)
  · exact fun q h => Empty.beyond (high q h) (by decide +kernel)

def scope : Crypto.Baseline.BorrowScope := ⟨Empty.code,fun q => q.toNat < 1048576⟩

theorem grant {base : Address} {n : Nat} (h : base.toNat + n ≤ 1048576) :
    covers scope.exclusive base n := by
  intro j hj
  change (base + BitVec.ofNat 64 j).toNat < 1048576
  have small : (BitVec.ofNat 64 j).toNat ≤ j := Nat.mod_le _ _
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem rights : FrameRights scope cpu (input .arm64) := by
  refine ⟨fun j hj => .inl (high _ ⟨j,hj,rfl⟩),grant (by decide +kernel),
    grant (by decide +kernel),grant (by decide +kernel),grant ?_,grant ?_⟩
  · rw [matchAddress,Empty.miss]
    decide +kernel
  · have fit : selected (input .arm64) < 256 := SessionPut.selected_bound _ _ _
    change (65536#64 + BitVec.ofNat 64 (200112 + 112 * selected (input .arm64))).toNat + 112 ≤ 1048576
    rw [index (by omega)]
    omega

theorem restore : ReturnAccess cpu := by
  refine ⟨⟨save.frameAligned,?_⟩⟩
  intro i
  apply writeWords_canRead _ _ _ 12
  have h : ∀ j : Fin 12, ram.canRead (917504 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by decide +kernel
  exact h i

end Discv5.OnWhoareyou.ARM64.Example
