import ImportedProofs.Discv5RandomRISCV64.CopyCompletion

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

attribute [local irreducible] staged copyEntered

theorem digest_byte {linked : LinkedImage} {s out : CPU}
    (result : CallResult (shaEntered linked s) out (message s))
    (i : Nat) (inside : i < 32) :
    out.mem.read8 (s.reg 2 + 176#64 + BitVec.ofNat 64 i) =
      (Reference.outputByte (keyBytes s) (goldWord s 32) i).toBitVec := by
  have bytes := result.digest
  rw [sha_output] at bytes
  have eq := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) bytes
  simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at eq
  rw [eq,Reference.outputByte_first _ _ _ inside,← digest_reference]
  simp only [EthLib.Base.packBytes,ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using inside)]
  rfl

theorem sha_stack_frame {linked : LinkedImage} {s : CPU}
    (lease : SHARegionGrant linked s) (p : Addr)
    (inside : (callerStack (shaEntered linked s)).Contains p) :
    (wholeFrame s).Contains p := by
  have bottom : (entryStack (shaEntered linked s)).toNat = (s.reg 2).toNat - 480 := by
    unfold entryStack
    rw [sha_stack,BitVec.toNat_sub_of_le]
    · rfl
    · exact lease.bottom
  have low : (wholeFrame s).base = entryStack (shaEntered linked s) := by
    unfold entryStack wholeFrame
    rw [sha_stack]
    rfl
  change (wholeFrame s).base.toNat ≤ p.toNat ∧ p.toNat < (wholeFrame s).base.toNat + 688
  change (entryStack (shaEntered linked s)).toNat ≤ p.toNat ∧
    p.toNat < (entryStack (shaEntered linked s)).toNat + 480 at inside
  rw [low]
  omega

theorem sha_digest_frame {linked : LinkedImage} {s : CPU}
    (lease : SHARegionGrant linked s) (p : Addr)
    (inside : (callerOutput (shaEntered linked s)).Contains p) :
    (localFrame s).Contains p := by
  have atDigest : ((shaEntered linked s).reg 11).toNat = (s.reg 2).toNat + 176 := by
    rw [sha_output,BitVec.toNat_add]
    change ((s.reg 2).toNat + 176) % 2^64 = _
    exact Nat.mod_eq_of_lt (by have := lease.top; omega)
  change ((shaEntered linked s).reg 11).toNat ≤ p.toNat ∧
    p.toNat < ((shaEntered linked s).reg 11).toNat + 32 at inside
  change (s.reg 2).toNat ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat + 208
  rw [atDigest] at inside
  omega

theorem digest_outside {linked : LinkedImage} {s out : CPU}
    (lease : SHARegionGrant linked s) (writes : FrameResult (shaEntered linked s) out)
    (a : Addr) (outside : ¬ (wholeFrame s).Contains a) :
    out.mem.read8 a = (staged linked s).mem.read8 a := by
  have plain := writes a (fun h => outside (sha_stack_frame lease a h))
    (fun h => outside (stack_region_inside s lease.bottom a (sha_digest_frame lease a h)))
  unfold Arm64.Memory.read8
  rw [plain]
  rfl

theorem digest_preserves_save {linked : LinkedImage} {s out : CPU}
    (lease : SHARegionGrant linked s) (writes : FrameResult (shaEntered linked s) out)
    (o : Nat) (within : o + 8 ≤ 104) :
    out.mem.read64 (s.reg 2 + BitVec.ofNat 64 o) =
      (staged linked s).mem.read64 (s.reg 2 + BitVec.ofNat 64 o) := by
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro i
  let a := s.reg 2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i.val
  have val : a.toNat = (s.reg 2).toNat + o + i.val := by
    have top := lease.top
    have idx := i.isLt
    unfold a
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : o < 2^64),Nat.mod_eq_of_lt (by omega : i.val < 2^64),
      Nat.mod_eq_of_lt (by omega : (s.reg 2).toNat + o < 2^64),Nat.mod_eq_of_lt (by omega)]
  have stack : ¬ (callerStack (shaEntered linked s)).Contains a := by
    have bound : (entryStack (shaEntered linked s)).toNat = (s.reg 2).toNat - 480 := by
      unfold entryStack
      rw [sha_stack,BitVec.toNat_sub_of_le]
      · rfl
      · exact lease.bottom
    intro h
    change _ ≤ a.toNat ∧ a.toNat < (entryStack (shaEntered linked s)).toNat + 480 at h
    rw [val,bound] at h
    have := lease.bottom
    omega
  have dest : ¬ (callerOutput (shaEntered linked s)).Contains a := by
    intro h
    change ((shaEntered linked s).reg 11).toNat ≤ a.toNat ∧ _ at h
    have dst : ((shaEntered linked s).reg 11).toNat = (s.reg 2).toNat + 176 := by
      rw [sha_output,BitVec.toNat_add]
      change ((s.reg 2).toNat + 176) % 2^64 = _
      exact Nat.mod_eq_of_lt (by have := lease.top; omega)
    rw [dst,val] at h
    have := i.isLt
    omega
  change out.mem.read8 a = (staged linked s).mem.read8 a
  unfold Arm64.Memory.read8
  rw [writes a stack dest]
  rfl

theorem digest_kept_region {linked : LinkedImage} {s out : CPU}
    (lease : SHARegionGrant linked s) (writes : FrameResult (shaEntered linked s) out)
    (stateValid : (stateRegion s).Valid) (frameState : (localFrame s).Disjoint (stateRegion s))
    (r : Region) (stack : (wholeFrame s).Disjoint r) (key : (stateRegion s).Disjoint r)
    (a : Addr) (seen : r.Contains a) : out.mem.read8 a = s.mem.read8 a :=
  (digest_outside lease writes a (fun h => stack a ⟨h,seen⟩)).trans
    (stage_preserves_region linked s (scratch_apart lease.top stateValid frameState)
      lease.top stateValid r (fun a h => stack a ⟨stack_region_inside s lease.bottom a h.1,h.2⟩) key a seen)

theorem digest_then_copy {linked : LinkedImage} {s digestOut out : CPU}
    (result : CallResult (shaEntered linked s) digestOut (message s))
    (copied : CopyEffect linked digestOut out) :
    ∀ i < portion s, out.mem.read8 (s.reg 18 + BitVec.ofNat 64 i) =
      (Reference.outputByte (keyBytes s) (goldWord s 32) i).toBitVec := by
  obtain ⟨_,stack,_,dest,count⟩ := sha_saved result
  have sizes : portion digestOut = portion s := by
    unfold portion remaining
    have c : digestOut.reg 19#5 = s.reg 19#5 := count
    rw [c]
  intro i within
  have h := copied.copied i (sizes.symm ▸ within)
  rw [dest,stack] at h
  exact h.trans (digest_byte result i (by unfold portion at within; omega))

end Discv5.Random.RISCV64
