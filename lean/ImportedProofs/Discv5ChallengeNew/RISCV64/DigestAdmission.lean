import ImportedProofs.Discv5ChallengeNew.RISCV64.DigestLayout

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (copyAddress copyEntered outputRegion portion remaining)
open Discv5.Copy.RISCV64 (pointer sourcePointer count output)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem digest_link (linked : LinkedImage) (t : CPU) :
    (copyEntered linked t).reg 1 = digestLink linked ∧
    Sail.BitVec.access (digestLink linked) 0 = 0#1 ∧
    (fieldBase linked).toNat + 20 ≤ (digestLink linked).toNat := by
  constructor
  · unfold copyEntered Discv5.Random.RISCV64.enteredState
    change ((Discv5.Random.RISCV64.copyPrepared linked
      (Discv5.Random.RISCV64.reduced (Discv5.Random.RISCV64.clamped t))).put 1 (digestLink linked)).reg 1 = _
    simp (config := {decide := true}) [reg_put]
  · cases linked <;> decide +kernel

theorem digest_admission {child t : CPU} (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy)
    (digest : DigestPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (state : VirtualState (RandomChildLayout layout linked child) m (copyEntered linked t))
    (system : SystemRegistersAgree initial m) (ram : RAMFrame ordinary initial m)
    (sp : t.reg 2 = digestStack s) (valid : (outputRegion t).Valid)
    (inside : ∀ a, (outputRegion t).Contains a → (slot s).Contains a) :
    Discv5.Copy.RISCV64.Entry copy (copyAddress linked) m := by
  have reg2 := state.regs.gprs 2
  have reg10 := state.regs.gprs 10
  have reg11 := state.regs.gprs 11
  have reg12 := state.regs.gprs 12
  have reg1 := state.regs.gprs 1
  change (m.regs.get? .x2).map id = some ((copyEntered linked t).reg 2#5) at reg2
  change (m.regs.get? .x10).map id = some ((copyEntered linked t).reg 10#5) at reg10
  change (m.regs.get? .x11).map id = some ((copyEntered linked t).reg 11#5) at reg11
  change (m.regs.get? .x12).map id = some ((copyEntered linked t).reg 12#5) at reg12
  change (m.regs.get? .x1).map id = some ((copyEntered linked t).reg 1#5) at reg1
  simp only [Option.map_id, id_eq] at reg2 reg10 reg11 reg12 reg1
  obtain ⟨dst, src, size, ret⟩ := Discv5.Random.RISCV64.native_copy_registers state
  obtain ⟨dest, source, width, _⟩ := Discv5.Random.RISCV64.copy_geometry linked t
  have sizeBound : portion t ≤ 32 := Nat.min_le_right _ _
  have extent : (count m).toNat = portion t := by
    change (output m).size = _
    rw [size, width, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let target : Region := ⟨t.reg 18, portion t⟩
  have targetEq : output m = target := by rw [output, dst, dest, extent]
  have inputEq : Discv5.Copy.RISCV64.input m = digestSource s (portion t) := by
    rw [Discv5.Copy.RISCV64.input, src, source, sp, extent]
    rfl
  have stack := Discv5.Random.RISCV64.copy_entered_preserves linked t 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨fit, align, _⟩ := copy_layout linked .sender
  obtain ⟨linkAt, even, below⟩ := digest_link linked t
  obtain ⟨dstValid, dstInside⟩ := digest_target valid inside
  obtain ⟨srcValid, srcInside⟩ := digest_span entry sizeBound
  have targetPC : (copyEntered linked t).pc = copyAddress linked := rfl
  refine ⟨?_, state.regs.pc.trans (congrArg some targetPC), ?_, ?_, ?_, ?_, ?_, inputEq.symm ▸ srcValid,
    ?_, targetEq.symm ▸ dstValid, ?_, ?_, ⟨_, reg2.trans (congrArg some (stack.trans sp)),
      (digest_stack entry).2⟩, ?_, ?_, ?_, ?_⟩
  · rw [random_copy_address]
    exact digest_loaded entry platform digest image ram
  · simp only [pointer, reg10, Option.getD_some]
  · simp only [sourcePointer, reg11, Option.getD_some]
  · simp only [count, reg12, Option.getD_some]
  · simp only [Discv5.Copy.RISCV64.link, reg1, Option.getD_some]
  · rw [random_copy_address]
    exact fit
  · rw [inputEq, targetEq]
    intro a h held
    exact (tail_frames entry).1 _ (srcInside a h) (dstInside _ held)
  · rw [random_copy_address, targetEq]
    intro a h held
    exact entry.separated a ⟨slot s, by simp [writeLoans], dstInside _ held⟩
      ⟨_, by simp [readLoans, codeLoans], h⟩
  · rw [random_copy_address]
    exact align
  · rw [ret, linkAt]
    exact even
  · rw [ret, linkAt]
    exact digest.executable
  · rw [random_copy_address, ret, linkAt]
    exact fun hit => Nat.not_lt_of_ge below hit.2
  · rw [random_copy_address, inputEq, targetEq]
    exact digest.ram m system ram target dstValid sizeBound dstInside

end Discv5.ChallengeNew.RISCV64
