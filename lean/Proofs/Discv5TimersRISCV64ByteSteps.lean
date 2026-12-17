import Proofs.Discv5TimersRISCV64Segments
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

def liveSlotTrace (base v18 : Address) := [observe (sitePC base 21) (siteAt 21) (v18 + 124#64)]

def liveSlotState (base word : Address) (s : Machine) :=
  let t22 := advanceData s (sitePC base 22) .x5 word
  t22

theorem liveSlot_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v18 + 124#64))
    (data : (mappedBytes (view p s) (v18 + 124#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (liveSlotTrace base v18) (liveSlotState base word s) ∧
      Kept s (liveSlotState base word s) := by
  let t22 := advanceData s (sitePC base 22) .x5 word
  have k22 : Kept s t22 := advance_kept (.refl s) _ _ _ rfl
  have r21 : BodyReplay base stop s [observe (sitePC base 21) (siteAt 21) (v18 + 124#64)] t22 := by
    have addr : effectiveAddress s (siteAt 21) = (v18 + 124#64) := by
      change (s.regs.get? .x18).getD 0 + 124#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 21) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 21 pc (.Regidx 18) (.Regidx 5) 124 v18 rfl arg18 input
    have loaded : (mappedBytes (view p s) (v18 + (124 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 21 22 _ rfl] at path
    exact path
  exact ⟨r21,k22⟩

def seenTrace (base v18 : Address) := [observe (sitePC base 25) (siteAt 25) (v18 + 137#64)]

def seenState (base word : Address) (s : Machine) :=
  let t26 := advanceData s (sitePC base 26) .x5 word
  t26

theorem seen_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v18 + 137#64))
    (data : (mappedBytes (view p s) (v18 + 137#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (seenTrace base v18) (seenState base word s) ∧
      Kept s (seenState base word s) := by
  let t26 := advanceData s (sitePC base 26) .x5 word
  have k26 : Kept s t26 := advance_kept (.refl s) _ _ _ rfl
  have r25 : BodyReplay base stop s [observe (sitePC base 25) (siteAt 25) (v18 + 137#64)] t26 := by
    have addr : effectiveAddress s (siteAt 25) = (v18 + 137#64) := by
      change (s.regs.get? .x18).getD 0 + 137#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 25) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 25 pc (.Regidx 18) (.Regidx 5) 137 v18 rfl arg18 input
    have loaded : (mappedBytes (view p s) (v18 + (137 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 25 26 _ rfl] at path
    exact path
  exact ⟨r25,k26⟩

def presenceTrace (base v18 : Address) := [observe (sitePC base 42) (siteAt 42) (v18 + 104#64)]

def presenceState (base word : Address) (s : Machine) :=
  let t43 := advanceData s (sitePC base 43) .x5 word
  t43

theorem presence_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v18 + 104#64))
    (data : (mappedBytes (view p s) (v18 + 104#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (presenceTrace base v18) (presenceState base word s) ∧
      Kept s (presenceState base word s) := by
  let t43 := advanceData s (sitePC base 43) .x5 word
  have k43 : Kept s t43 := advance_kept (.refl s) _ _ _ rfl
  have r42 : BodyReplay base stop s [observe (sitePC base 42) (siteAt 42) (v18 + 104#64)] t43 := by
    have addr : effectiveAddress s (siteAt 42) = (v18 + 104#64) := by
      change (s.regs.get? .x18).getD 0 + 104#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 42) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 42 pc (.Regidx 18) (.Regidx 5) 104 v18 rfl arg18 input
    have loaded : (mappedBytes (view p s) (v18 + (104 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 42 43 _ rfl] at path
    exact path
  exact ⟨r42,k43⟩

def pendingTrace (base v18 : Address) := [observe (sitePC base 45) (siteAt 45) (v18 + 108#64)]

def pendingState (base word : Address) (s : Machine) :=
  let t46 := advanceData s (sitePC base 46) .x5 word
  t46

theorem pending_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v18 + 108#64))
    (data : (mappedBytes (view p s) (v18 + 108#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (pendingTrace base v18) (pendingState base word s) ∧
      Kept s (pendingState base word s) := by
  let t46 := advanceData s (sitePC base 46) .x5 word
  have k46 : Kept s t46 := advance_kept (.refl s) _ _ _ rfl
  have r45 : BodyReplay base stop s [observe (sitePC base 45) (siteAt 45) (v18 + 108#64)] t46 := by
    have addr : effectiveAddress s (siteAt 45) = (v18 + 108#64) := by
      change (s.regs.get? .x18).getD 0 + 108#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 45) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 45 pc (.Regidx 18) (.Regidx 5) 108 v18 rfl arg18 input
    have loaded : (mappedBytes (view p s) (v18 + (108 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 45 46 _ rfl] at path
    exact path
  exact ⟨r45,k46⟩

def setPendingTrace (base v21 : Address) := [observe (sitePC base 65) (siteAt 65) (v21 + 108#64)]

def setPendingState (p : Placement) (base v21 v5 : Address) (s : Machine) :=
  let t66 := stored8 p base 65 s (v21 + 108#64) v5
  t66

theorem setPending_run {p : Placement} {s : Machine} {base stop v21 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (arg21 : s.regs.get? .x21 = some v21)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 65)) (v21 + 108#64) (p.physical (v21 + 108#64)) 1) :
    BodyReplay base stop s (setPendingTrace base v21) (setPendingState p base v21 v5 s) := by
  let t66 := stored8 p base 65 s (v21 + 108#64) v5
  have r65 : BodyReplay base stop s [observe (sitePC base 65) (siteAt 65) (v21 + 108#64)] t66 := by
    have addr : effectiveAddress s (siteAt 65) = (v21 + 108#64) := by
      change (s.regs.get? .x21).getD 0 + 108#64 = _
      rw [arg21]
      rfl
    have path := store8 (region _ (.refl s) rfl) 65 pc (.Regidx 5) (.Regidx 21) 108 v21 v5 rfl arg21 arg5 grant
    rw [observed,addr] at path
    exact path
  exact r65

end Discv5.Timers.RISCV64
