import Requirements.Discv5MsgFinishARM64
import Proofs.Discv5MsgFinishARM64Prepare
import Proofs.Discv5RLPHeaderARM64
import Proofs.Discv5RLPHeaderEthLib
import Proofs.Discv5CopyARM64Replay
import Requirements.Discv5RLPHeaderARM64
import Requirements.Discv5CopyARM64

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other write_same)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev CheckedHeader := Discv5.RLPHeader.ARM64.EqualStatement
abbrev CheckedCopy := Discv5.Baseline.Equal Discv5.Copy.ARM64.requirements

theorem header_target_nat {s : State} (entry : Entry s) :
    (headerTarget s.pc).toNat = s.pc.toNat - 9072 := by
  unfold headerTarget
  have lower := entry.calleesBelow
  rw [BitVec.toNat_sub_of_le (by change 9072 ≤ s.pc.toNat; omega)]
  rfl

theorem copy_target_nat {s : State} (entry : Entry s) :
    (copyTarget s.pc).toNat = s.pc.toNat - 9344 := by
  unfold copyTarget
  rw [BitVec.toNat_sub_of_le entry.calleesBelow]
  rfl

theorem header_code_valid {s : State} (entry : Entry s) : (headerCode s).Valid := by
  change (headerTarget s.pc).toNat + 76 ≤ 2^64
  rw [header_target_nat entry]
  have bound := s.pc.isLt
  omega

theorem copy_code_valid {s : State} (entry : Entry s) : (copyCode s).Valid := by
  change (copyTarget s.pc).toNat + 48 ≤ 2^64
  rw [copy_target_nat entry]
  have bound := s.pc.isLt
  omega

theorem site_toNat {s : State} (entry : Entry s) (i : Site) :
    (sitePC s.pc i).toNat = s.pc.toNat + 4 * i.val := by
  have valid := entry.callerValid
  change s.pc.toNat + 152 ≤ 2^64 at valid
  have small := i.isLt
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem header_live {s : State} {mem : Memory} (entry : Entry s) (frame : MemFrame s mem) :
    RLPHeader.ARM64.ImageLoaded (headerTarget s.pc) mem := by
  intro i
  obtain ⟨aligned, exec, decoded⟩ := entry.headerImage i
  refine ⟨aligned, (frame.execute _ _).trans exec, ?_⟩
  apply Eq.trans (read32_agrees (before := s.mem) ?_) decoded
  intro j hj
  have inside : (headerCode s).Contains
      (headerTarget s.pc + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (header_code_valid entry) (by change 4 * i.val + j < 76; have := i.isLt; omega)
  exact frame.outside _ (entry.separateStack _ (by simp [code]) _ inside)
    (entry.outputCode _ (by simp [code]) _ inside)

theorem copy_live {s : State} {mem : Memory} (entry : Entry s) (frame : MemFrame s mem) :
    Copy.ARM64.ImageLoaded (copyTarget s.pc) mem := by
  intro i
  obtain ⟨aligned, exec, decoded⟩ := entry.copyImage i
  refine ⟨aligned, (frame.execute _ _).trans exec, ?_⟩
  apply Eq.trans (read32_agrees (before := s.mem) ?_) decoded
  intro j hj
  have inside : (copyCode s).Contains
      (copyTarget s.pc + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (copy_code_valid entry) (by change 4 * i.val + j < 48; have := i.isLt; omega)
  exact frame.outside _ (entry.separateStack _ (by simp [code]) _ inside)
    (entry.outputCode _ (by simp [code]) _ inside)

def enterChild (s : State) (resume target : Address) : State := writeAt s 30 resume target

theorem direct_call {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (target delta : Address) (opcode : instructions[i.val]! = .bl delta)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (jump : sitePC initial.pc i + delta = target) :
    Replay initial.pc (returnPC initial) s [plain initial.pc i] (enterChild s (sitePC initial.pc j) target) := by
  apply cursor.instruction entry
  · rw [opcode]
    change writeAt s 30 (s.pc + 4#64) (s.pc + delta) = _
    rw [cursor.pc, site_add _ i j _ next, jump]
    rfl
  · rw [opcode]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

theorem output_slice {s : State} (entry : Entry s) (off width : Nat)
    (fits : off + width ≤ (output s).size) :
    (Region.mk (destination s + BitVec.ofNat 64 off) width).Valid := by
  change (destination s + BitVec.ofNat 64 off).toNat + width ≤ 2^64
  have outer := output_nowrap entry
  change (destination s).toNat + (output s).size < 2^64 at outer
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem output_slice_sub {s : State} (entry : Entry s) (off width : Nat)
    (fits : off + width ≤ (output s).size) {a : Address}
    (inside : (Region.mk (destination s + BitVec.ofNat 64 off) width).Contains a) :
    (output s).Contains a := by
  have outer := output_nowrap entry
  change (destination s).toNat + (output s).size < 2^64 at outer
  change (destination s + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
    a.toNat < (destination s + BitVec.ofNat 64 off).toNat + width at inside
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at inside
  change (destination s).toNat ≤ a.toNat ∧ a.toNat < (destination s).toNat + (output s).size
  omega

theorem within_of_contains {region : Region} {a : Address} (inside : region.Contains a) :
    Copy.ARM64.Within region.base region.size a := by
  let i := a.toNat - region.base.toNat
  change region.base.toNat ≤ a.toNat ∧ a.toNat < region.base.toNat + region.size at inside
  refine ⟨i, by unfold i; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have habs := a.isLt
  have sum : region.base.toNat + i = a.toNat := by unfold i; omega
  have small : i < 2^64 := by unfold i; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, sum, Nat.mod_eq_of_lt habs]

theorem within_implies_contains {region : Region} (valid : region.Valid) {a : Address}
    (inside : Copy.ARM64.Within region.base region.size a) : region.Contains a := by
  obtain ⟨i, hi, diff⟩ := inside
  exact diff ▸ offset_in valid hi

end Discv5.MsgFinish.ARM64
