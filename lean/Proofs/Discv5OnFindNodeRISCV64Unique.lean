import Proofs.Discv5OnFindNodeRISCV64Arithmetic
namespace Discv5.OnFindNode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginUniqueTrace (base : Address) := [mark base 46,
  mark base 47,
  mark base 48,
  mark base 49]

def beginUniqueState (base v26 : Address) (s : Machine) :=
  let t47 := advanceData s (sitePC base 47) .x17 12288
  let t48 := advanceData t47 (sitePC base 48) .x17 13280
  let t49 := advanceData t48 (sitePC base 49) .x6 (v26 + 13280)
  let t50 := advanceData t49 (sitePC base 50) .x7 0
  t50

theorem beginUnique_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (beginUniqueTrace base) (beginUniqueState base v26 s) ∧
      Kept s (beginUniqueState base v26 s) := by
  let t47 := advanceData s (sitePC base 47) .x17 12288
  let t48 := advanceData t47 (sitePC base 48) .x17 13280
  let t49 := advanceData t48 (sitePC base 49) .x6 (v26 + 13280)
  let t50 := advanceData t49 (sitePC base 50) .x7 0
  have k47 : Kept s t47 := advance_kept (.refl s) _ _ _ rfl
  have k48 : Kept s t48 := advance_kept k47 _ _ _ rfl
  have k49 : Kept s t49 := advance_kept k48 _ _ _ rfl
  have k50 : Kept s t50 := advance_kept k49 _ _ _ rfl
  have r46 : BodyReplay base stop s [mark base 46] t47 := by
    have run := upper_register (region _ (.refl s) rfl) 46 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] t48 := by
    have h17 : t47.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k47 rfl) 47 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (992) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop t48 [mark base 48] t49 := by
    have h26 : t48.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t48.regs.get? .x17 = some 13280 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k48 rfl) 48 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 6) v26 13280 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  have r49 : BodyReplay base stop t49 [mark base 49] t50 := by
    have run := add_register_immediate (region _ k49 rfl) 49 (read_put _ _ _)
      (.Regidx 0) (.Regidx 7) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 49 50 _ rfl] at run
    exact run
  exact ⟨r46.append (r47.append (r48.append (r49))),k50⟩

def priorDistanceTrace (base v7 v6 : Address) := [mark base 51,
  mark base 52,
  observe (sitePC base 53) (siteAt 53) (((v7 <<< 3) + v6) + 0#64)]

def priorDistanceState (base v7 v6 word : Address) (s : Machine) :=
  let t52 := advanceData s (sitePC base 52) .x28 (v7 <<< 3)
  let t53 := advanceData t52 (sitePC base 53) .x28 ((v7 <<< 3) + v6)
  let t54 := advanceData t53 (sitePC base 54) .x28 word
  t54

theorem priorDistance_run {p : Placement} {s : Machine} {base stop v7 v6 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg7 : s.regs.get? .x7 = some v7)
    (arg6 : s.regs.get? .x6 = some v6)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (((v7 <<< 3) + v6) + 0#64))
    (data : mappedBytes (view p s) (((v7 <<< 3) + v6) + 0#64) 8 = word) :
    BodyReplay base stop s (priorDistanceTrace base v7 v6) (priorDistanceState base v7 v6 word s) ∧
      Kept s (priorDistanceState base v7 v6 word s) := by
  let t52 := advanceData s (sitePC base 52) .x28 (v7 <<< 3)
  let t53 := advanceData t52 (sitePC base 53) .x28 ((v7 <<< 3) + v6)
  let t54 := advanceData t53 (sitePC base 54) .x28 word
  have k52 : Kept s t52 := advance_kept (.refl s) _ _ _ rfl
  have k53 : Kept s t53 := advance_kept k52 _ _ _ rfl
  have k54 : Kept s t54 := advance_kept k53 _ _ _ rfl
  have r51 : BodyReplay base stop s [mark base 51] t52 := by
    have run := shift_left_3 (region _ (.refl s) rfl) 51 pc
      (.Regidx 7) (.Regidx 28) v7 rfl arg7
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have r52 : BodyReplay base stop t52 [mark base 52] t53 := by
    have h28 : t52.regs.get? .x28 = some (v7 <<< 3) :=
      (advance_here _ _ _ _ (by decide))
    have h6 : t52.regs.get? .x6 = some v6 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg6)
    have run := add_registers (region _ k52 rfl) 52 (read_put _ _ _)
      (.Regidx 6) (.Regidx 28) (.Regidx 28) (v7 <<< 3) v6 rfl h28 h6
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have r53 : BodyReplay base stop t53 [observe (sitePC base 53) (siteAt 53) (((v7 <<< 3) + v6) + 0#64)] t54 := by
    have h28 : t53.regs.get? .x28 = some ((v7 <<< 3) + v6) :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t53 (siteAt 53) = (((v7 <<< 3) + v6) + 0#64) := by
      change (t53.regs.get? .x28).getD 0 + 0#64 = _
      rw [h28]
      rfl
    have input := grant _ (kept_put k53 .nextPC (fallPC base 53) rfl) rfl
    have path := load_dword (region _ k53 rfl) 53 (read_put _ _ _) (.Regidx 28) (.Regidx 28) 0 ((v7 <<< 3) + v6) rfl h28 input
    have loaded : mappedBytes (view p t53) (((v7 <<< 3) + v6) + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 53 54 _ rfl] at path
    exact path
  exact ⟨r51.append (r52.append (r53)),k54⟩

def skipPriorTrace (base : Address) := [mark base 55,
  mark base 56]

def skipPriorState (base v7 : Address) (s : Machine) :=
  let t56 := advanceData s (sitePC base 56) .x7 (v7 + 1)
  let t57 := branchState t56 (sitePC base 50)
  t57

theorem skipPrior_run {p : Placement} {s : Machine} {base stop v7 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg7 : s.regs.get? .x7 = some v7) :
    BodyReplay base stop s (skipPriorTrace base) (skipPriorState base v7 s) ∧
      Kept s (skipPriorState base v7 s) := by
  let t56 := advanceData s (sitePC base 56) .x7 (v7 + 1)
  let t57 := branchState t56 (sitePC base 50)
  have k56 : Kept s t56 := advance_kept (.refl s) _ _ _ rfl
  have k57 : Kept s t57 := kept_put (kept_put k56 .nextPC _ rfl) .PC _ rfl
  have r55 : BodyReplay base stop s [mark base 55] t56 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 55 pc
      (.Regidx 7) (.Regidx 7) (1) v7 rfl arg7
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have r56 : BodyReplay base stop t56 [mark base 56] t57 := by
    have next := region _ (kept_put k56 .nextPC (fallPC base 56) rfl) rfl
    exact jumpAt (region _ k56 rfl) 56 50 (read_put _ _ _) (-20) rfl rfl next.compressed
  exact ⟨r55.append (r56),k57⟩

def appendAddressTrace (base : Address) := [mark base 57,
  mark base 58]

def appendAddressState (base v20 v6 : Address) (s : Machine) :=
  let t58 := advanceData s (sitePC base 58) .x28 (v20 <<< 3)
  let t59 := advanceData t58 (sitePC base 59) .x28 ((v20 <<< 3) + v6)
  t59

theorem appendAddress_run {p : Placement} {s : Machine} {base stop v20 v6 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (arg20 : s.regs.get? .x20 = some v20)
    (arg6 : s.regs.get? .x6 = some v6) :
    BodyReplay base stop s (appendAddressTrace base) (appendAddressState base v20 v6 s) ∧
      Kept s (appendAddressState base v20 v6 s) := by
  let t58 := advanceData s (sitePC base 58) .x28 (v20 <<< 3)
  let t59 := advanceData t58 (sitePC base 59) .x28 ((v20 <<< 3) + v6)
  have k58 : Kept s t58 := advance_kept (.refl s) _ _ _ rfl
  have k59 : Kept s t59 := advance_kept k58 _ _ _ rfl
  have r57 : BodyReplay base stop s [mark base 57] t58 := by
    have run := shift_left_3 (region _ (.refl s) rfl) 57 pc
      (.Regidx 20) (.Regidx 28) v20 rfl arg20
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have r58 : BodyReplay base stop t58 [mark base 58] t59 := by
    have h28 : t58.regs.get? .x28 = some (v20 <<< 3) :=
      (advance_here _ _ _ _ (by decide))
    have h6 : t58.regs.get? .x6 = some v6 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg6)
    have run := add_registers (region _ k58 rfl) 58 (read_put _ _ _)
      (.Regidx 6) (.Regidx 28) (.Regidx 28) (v20 <<< 3) v6 rfl h28 h6
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  exact ⟨r57.append (r58),k59⟩

def putDistanceTrace (base v28 : Address) := [observe (sitePC base 59) (siteAt 59) (v28 + 0#64)]

def putDistanceState (p : Placement) (base v28 v22 : Address) (s : Machine) :=
  let t60 := storedWord p base 59 s (v28 + 0#64) v22
  t60

theorem putDistance_run {p : Placement} {s : Machine} {base stop v28 v22 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 59))
    (arg28 : s.regs.get? .x28 = some v28)
    (arg22 : s.regs.get? .x22 = some v22)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 59)) (v28 + 0#64) (p.physical (v28 + 0#64)))
    (aligned : (v28 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (putDistanceTrace base v28) (putDistanceState p base v28 v22 s) := by
  let t60 := storedWord p base 59 s (v28 + 0#64) v22
  have r59 : BodyReplay base stop s [observe (sitePC base 59) (siteAt 59) (v28 + 0#64)] t60 := by
    have addr : effectiveAddress s (siteAt 59) = (v28 + 0#64) := by
      change (s.regs.get? .x28).getD 0 + 0#64 = _
      rw [arg28]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 59 pc (.Regidx 22) (.Regidx 28) 0 v28 v22 rfl arg28 arg22 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r59

def addedDistanceTrace (base : Address) := [mark base 60,
  mark base 61]

def addedDistanceState (base v20 : Address) (s : Machine) :=
  let t61 := advanceData s (sitePC base 61) .x20 (v20 + 1)
  let t62 := branchState t61 (sitePC base 33)
  t62

theorem addedDistance_run {p : Placement} {s : Machine} {base stop v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60))
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (addedDistanceTrace base) (addedDistanceState base v20 s) ∧
      Kept s (addedDistanceState base v20 s) := by
  let t61 := advanceData s (sitePC base 61) .x20 (v20 + 1)
  let t62 := branchState t61 (sitePC base 33)
  have k61 : Kept s t61 := advance_kept (.refl s) _ _ _ rfl
  have k62 : Kept s t62 := kept_put (kept_put k61 .nextPC _ rfl) .PC _ rfl
  have r60 : BodyReplay base stop s [mark base 60] t61 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 60 pc
      (.Regidx 20) (.Regidx 20) (1) v20 rfl arg20
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have r61 : BodyReplay base stop t61 [mark base 61] t62 := by
    have next := region _ (kept_put k61 .nextPC (fallPC base 61) rfl) rfl
    exact jumpAt (region _ k61 rfl) 61 33 (read_put _ _ _) (-88) rfl rfl next.compressed
  exact ⟨r60.append (r61),k62⟩

end Discv5.OnFindNode.RISCV64
