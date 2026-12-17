import Proofs.Discv5OnNodesRISCV64Segments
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

def purposeTrace (base v9 : Address) := [observe (sitePC base 44) (siteAt 44) (v9 + 126#64)]

def purposeState (base word : Address) (s : Machine) :=
  let t45 := advanceData s (sitePC base 45) .x5 word
  t45

theorem purpose_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v9 + 126#64))
    (data : (mappedBytes (view p s) (v9 + 126#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (purposeTrace base v9) (purposeState base word s) ∧
      Kept s (purposeState base word s) := by
  let t45 := advanceData s (sitePC base 45) .x5 word
  have k45 : Kept s t45 := advance_kept (.refl s) _ _ _ rfl
  have r44 : BodyReplay base stop s [observe (sitePC base 44) (siteAt 44) (v9 + 126#64)] t45 := by
    have addr : effectiveAddress s (siteAt 44) = (v9 + 126#64) := by
      change (s.regs.get? .x9).getD 0 + 126#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 44) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 44 pc (.Regidx 9) (.Regidx 5) 126 v9 rfl arg9 input
    have loaded : (mappedBytes (view p s) (v9 + (126 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 44 45 _ rfl] at path
    exact path
  exact ⟨r44,k45⟩

def whichTrace (base v9 : Address) := [observe (sitePC base 47) (siteAt 47) (v9 + 127#64)]

def whichState (base word : Address) (s : Machine) :=
  let t48 := advanceData s (sitePC base 48) .x5 word
  t48

theorem which_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 47))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v9 + 127#64))
    (data : (mappedBytes (view p s) (v9 + 127#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (whichTrace base v9) (whichState base word s) ∧
      Kept s (whichState base word s) := by
  let t48 := advanceData s (sitePC base 48) .x5 word
  have k48 : Kept s t48 := advance_kept (.refl s) _ _ _ rfl
  have r47 : BodyReplay base stop s [observe (sitePC base 47) (siteAt 47) (v9 + 127#64)] t48 := by
    have addr : effectiveAddress s (siteAt 47) = (v9 + 127#64) := by
      change (s.regs.get? .x9).getD 0 + 127#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 47) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 47 pc (.Regidx 9) (.Regidx 5) 127 v9 rfl arg9 input
    have loaded : (mappedBytes (view p s) (v9 + (127 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 47 48 _ rfl] at path
    exact path
  exact ⟨r47,k48⟩

def oldTotalTrace (base v9 : Address) := [observe (sitePC base 94) (siteAt 94) (v9 + 138#64)]

def oldTotalState (base word : Address) (s : Machine) :=
  let t80 := advanceData s (sitePC base 95) .x5 word
  t80

theorem oldTotal_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 94))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v9 + 138#64))
    (data : (mappedBytes (view p s) (v9 + 138#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (oldTotalTrace base v9) (oldTotalState base word s) ∧
      Kept s (oldTotalState base word s) := by
  let t80 := advanceData s (sitePC base 95) .x5 word
  have k80 : Kept s t80 := advance_kept (.refl s) _ _ _ rfl
  have r79 : BodyReplay base stop s [observe (sitePC base 94) (siteAt 94) (v9 + 138#64)] t80 := by
    have addr : effectiveAddress s (siteAt 94) = (v9 + 138#64) := by
      change (s.regs.get? .x9).getD 0 + 138#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 94) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 94 pc (.Regidx 9) (.Regidx 5) 138 v9 rfl arg9 input
    have loaded : (mappedBytes (view p s) (v9 + (138 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 94 95 _ rfl] at path
    exact path
  exact ⟨r79,k80⟩

def setTotalTrace (base v9 : Address) := [observe (sitePC base 101) (siteAt 101) (v9 + 138#64)]

def setTotalState (p : Placement) (base v9 v5 : Address) (s : Machine) :=
  let t87 := stored8 p base 101 s (v9 + 138#64) v5
  t87

theorem setTotal_run {p : Placement} {s : Machine} {base stop v9 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 101))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 101)) (v9 + 138#64) (p.physical (v9 + 138#64)) 1) :
    BodyReplay base stop s (setTotalTrace base v9) (setTotalState p base v9 v5 s) := by
  let t87 := stored8 p base 101 s (v9 + 138#64) v5
  have r86 : BodyReplay base stop s [observe (sitePC base 101) (siteAt 101) (v9 + 138#64)] t87 := by
    have addr : effectiveAddress s (siteAt 101) = (v9 + 138#64) := by
      change (s.regs.get? .x9).getD 0 + 138#64 = _
      rw [arg9]
      rfl
    have path := store8 (region _ (.refl s) rfl) 101 pc (.Regidx 5) (.Regidx 9) 138 v9 v5 rfl arg9 arg5 grant
    rw [observed,addr] at path
    exact path
  exact r86

def seenTrace (base v9 : Address) := [observe (sitePC base 102) (siteAt 102) (v9 + 137#64)]

def seenState (base word : Address) (s : Machine) :=
  let t88 := advanceData s (sitePC base 103) .x6 word
  t88

theorem seen_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 102))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v9 + 137#64))
    (data : (mappedBytes (view p s) (v9 + 137#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (seenTrace base v9) (seenState base word s) ∧
      Kept s (seenState base word s) := by
  let t88 := advanceData s (sitePC base 103) .x6 word
  have k88 : Kept s t88 := advance_kept (.refl s) _ _ _ rfl
  have r87 : BodyReplay base stop s [observe (sitePC base 102) (siteAt 102) (v9 + 137#64)] t88 := by
    have addr : effectiveAddress s (siteAt 102) = (v9 + 137#64) := by
      change (s.regs.get? .x9).getD 0 + 137#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 102) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 102 pc (.Regidx 9) (.Regidx 6) 137 v9 rfl arg9 input
    have loaded : (mappedBytes (view p s) (v9 + (137 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 102 103 _ rfl] at path
    exact path
  exact ⟨r87,k88⟩

def setSeenTrace (base v9 : Address) := [observe (sitePC base 104) (siteAt 104) (v9 + 137#64)]

def setSeenState (p : Placement) (base v9 v6 : Address) (s : Machine) :=
  let t90 := stored8 p base 104 s (v9 + 137#64) v6
  t90

theorem setSeen_run {p : Placement} {s : Machine} {base stop v9 v6 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 104))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg6 : s.regs.get? .x6 = some v6)
    (grant : Discv5.ENREndpoint.RISCV64.OrdinaryWrite (put s .nextPC (fallPC base 104)) (v9 + 137#64) (p.physical (v9 + 137#64)) 1) :
    BodyReplay base stop s (setSeenTrace base v9) (setSeenState p base v9 v6 s) := by
  let t90 := stored8 p base 104 s (v9 + 137#64) v6
  have r89 : BodyReplay base stop s [observe (sitePC base 104) (siteAt 104) (v9 + 137#64)] t90 := by
    have addr : effectiveAddress s (siteAt 104) = (v9 + 137#64) := by
      change (s.regs.get? .x9).getD 0 + 137#64 = _
      rw [arg9]
      rfl
    have path := store8 (region _ (.refl s) rfl) 104 pc (.Regidx 6) (.Regidx 9) 137 v9 v6 rfl arg9 arg6 grant
    rw [observed,addr] at path
    exact path
  exact r89

end Discv5.OnNodes.RISCV64
