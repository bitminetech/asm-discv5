import ImportedProofs.Secp256k1Sign.WhoEmptyOpenX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

open Discv5.OnWhoareyou.Empty (input code)
open Discv5.RecordBuild.Change (covers)

theorem high (q : Address) (h : textByte cpu q) : code q := by
  obtain ⟨j,hj,rfl⟩ := h
  change j < 608 at hj
  change 1048576 ≤ (2097152#64 + BitVec.ofNat 64 j).toNat
  rw [index (by omega)]
  omega

theorem access : TextAccess .linuxNode cpu (input .x86_64) Empty.code := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,high,by decide +kernel⟩
  · intro e; cases e <;> decide +kernel
  · intro q h
    have hi := high q h
    refine ⟨(away _ (.inr hi)).1,(away _ (.inr hi)).2,Empty.beyond hi (by decide +kernel),
      ?_,Empty.beyond hi (by decide +kernel)⟩
    · exact fun b => (Nat.not_lt_of_ge (show 526336 ≤ q.toNat from
        Nat.le_trans (by decide : 526336 ≤ 1048576) hi)) (low q (.inl b))
  · intro q h b
    change (RequestFind.X86_64.stack entered).Contains q at b
    rw [RequestFind.X86_64.stack,shape.2.2.1] at b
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

theorem rights : FrameRights scope cpu (input .x86_64) := by
  refine ⟨fun j hj => .inl (high _ ⟨j,hj,rfl⟩),grant (by decide +kernel),
    grant (by decide +kernel),fun j hj => .inr (grant (base := cpu.regs.rsp) (n := 8) (by decide +kernel) j hj),
    grant (by decide +kernel),grant (by decide +kernel),grant ?_,grant ?_⟩
  · rw [matchAddress,Empty.miss]
    decide +kernel
  · have fit : selected (input .x86_64) < 256 := SessionPut.selected_bound _ _ _
    change (65536#64 + BitVec.ofNat 64 (200112 + 112 * selected (input .x86_64))).toNat + 112 ≤ 1048576
    rw [index (by omega)]
    omega

theorem restore : ReturnAccess cpu := by
  refine ⟨rfl,?_⟩
  have ret : IDVerify.X86_64.CallerABI.returnPC cpu = 3145728 := by decide +kernel
  rw [ret]
  decide +kernel

end Discv5.OnWhoareyou.X86_64.Example
