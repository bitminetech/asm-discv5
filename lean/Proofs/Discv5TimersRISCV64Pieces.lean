import Proofs.Discv5TimersRISCV64FrameSteps
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base v26 : Address) := [observe (sitePC base 15) (siteAt 15) (v26 + 8#64)]

def readStateState (base word : Address) (s : Machine) :=
  let t16 := advanceData s (sitePC base 16) .x9 word
  t16

theorem readState_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 15))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 8#64))
    (data : mappedBytes (view p s) (v26 + 8#64) 8 = word) :
    BodyReplay base stop s (readStateTrace base v26) (readStateState base word s) ∧
      Kept s (readStateState base word s) := by
  let t16 := advanceData s (sitePC base 16) .x9 word
  have k16 : Kept s t16 := advance_kept (.refl s) _ _ _ rfl
  have r15 : BodyReplay base stop s [observe (sitePC base 15) (siteAt 15) (v26 + 8#64)] t16 := by
    have addr : effectiveAddress s (siteAt 15) = (v26 + 8#64) := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 15) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 15 pc (.Regidx 26) (.Regidx 9) 8 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 15 16 _ rfl] at path
    exact path
  exact ⟨r15,k16⟩

def readClockTrace (base v26 : Address) := [observe (sitePC base 16) (siteAt 16) (v26 + 24#64)]

def readClockState (base word : Address) (s : Machine) :=
  let t17 := advanceData s (sitePC base 17) .x20 word
  t17

theorem readClock_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 24#64))
    (data : mappedBytes (view p s) (v26 + 24#64) 8 = word) :
    BodyReplay base stop s (readClockTrace base v26) (readClockState base word s) ∧
      Kept s (readClockState base word s) := by
  let t17 := advanceData s (sitePC base 17) .x20 word
  have k17 : Kept s t17 := advance_kept (.refl s) _ _ _ rfl
  have r16 : BodyReplay base stop s [observe (sitePC base 16) (siteAt 16) (v26 + 24#64)] t17 := by
    have addr : effectiveAddress s (siteAt 16) = (v26 + 24#64) := by
      change (s.regs.get? .x26).getD 0 + 24#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 16) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 16 pc (.Regidx 26) (.Regidx 20) 24 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 16 17 _ rfl] at path
    exact path
  exact ⟨r16,k17⟩

end Discv5.Timers.RISCV64
