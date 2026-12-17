import Proofs.Discv5OnNodesRISCV64InputTests
namespace Discv5.OnNodes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readSizeTrace (base v26 : Address) := [observe (sitePC base 15) (siteAt 15) (v26 + 72#64)]

def readSizeState (base word : Address) (s : Machine) :=
  let t16 := advanceData s (sitePC base 16) .x5 word
  t16

theorem readSize_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 72#64))
    (data : mappedBytes (view p s) (v26 + 72#64) 8 = word) :
    BodyReplay base stop s (readSizeTrace base v26) (readSizeState base word s) ∧
      Kept s (readSizeState base word s) := by
  let t16 := advanceData s (sitePC base 16) .x5 word
  have k16 : Kept s t16 := advance_kept (.refl s) _ _ _ rfl
  have r15 : BodyReplay base stop s [observe (sitePC base 15) (siteAt 15) (v26 + 72#64)] t16 := by
    have addr : effectiveAddress s (siteAt 15) = (v26 + 72#64) := by
      change (s.regs.get? .x26).getD 0 + 72#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 15) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 15 pc (.Regidx 26) (.Regidx 5) 72 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (72 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 15 16 _ rfl] at path
    exact path
  exact ⟨r15,k16⟩

def takeTotalTrace (base : Address) := [mark base 24]

def takeTotalState (base v10 : Address) (s : Machine) :=
  let t25 := advanceData s (sitePC base 25) .x23 v10
  t25

theorem takeTotal_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takeTotalTrace base) (takeTotalState base v10 s) ∧
      Kept s (takeTotalState base v10 s) := by
  let t25 := advanceData s (sitePC base 25) .x23 v10
  have k25 : Kept s t25 := advance_kept (.refl s) _ _ _ rfl
  have r24 : BodyReplay base stop s [mark base 24] t25 := by
    have run := move_register (region _ (.refl s) rfl) 24 pc
      (.Regidx 10) (.Regidx 23) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  exact ⟨r24,k25⟩

def readKindTrace (base v10 : Address) := [mark base 29,
  observe (sitePC base 30) (siteAt 30) (v10 + 0#64)]

def readKindState (base v10 word : Address) (s : Machine) :=
  let t30 := advanceData s (sitePC base 30) .x22 v10
  let t31 := advanceData t30 (sitePC base 31) .x5 word
  t31

theorem readKind_run {p : Placement} {s : Machine} {base stop v10 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (arg10 : s.regs.get? .x10 = some v10)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v10 + 0#64))
    (data : mappedBytes (view p s) (v10 + 0#64) 8 = word) :
    BodyReplay base stop s (readKindTrace base v10) (readKindState base v10 word s) ∧
      Kept s (readKindState base v10 word s) := by
  let t30 := advanceData s (sitePC base 30) .x22 v10
  let t31 := advanceData t30 (sitePC base 31) .x5 word
  have k30 : Kept s t30 := advance_kept (.refl s) _ _ _ rfl
  have k31 : Kept s t31 := advance_kept k30 _ _ _ rfl
  have r29 : BodyReplay base stop s [mark base 29] t30 := by
    have run := move_register (region _ (.refl s) rfl) 29 pc
      (.Regidx 10) (.Regidx 22) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have r30 : BodyReplay base stop t30 [observe (sitePC base 30) (siteAt 30) (v10 + 0#64)] t31 := by
    have h22 : t30.regs.get? .x22 = some v10 :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t30 (siteAt 30) = (v10 + 0#64) := by
      change (t30.regs.get? .x22).getD 0 + 0#64 = _
      rw [h22]
      rfl
    have input := grant _ (kept_put k30 .nextPC (fallPC base 30) rfl) rfl
    have path := load_dword (region _ k30 rfl) 30 (read_put _ _ _) (.Regidx 22) (.Regidx 5) 0 v10 rfl h22 input
    have loaded : mappedBytes (view p t30) (v10 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 30 31 _ rfl] at path
    exact path
  exact ⟨r29.append (r30),k31⟩

end Discv5.OnNodes.RISCV64
