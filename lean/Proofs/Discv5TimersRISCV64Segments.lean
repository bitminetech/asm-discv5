import Proofs.Discv5TimersRISCV64Cells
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

def requestsTrace (base : Address) := [mark base 17,
  mark base 18,
  mark base 19,
  mark base 20]

def requestsState (base v9 : Address) (s : Machine) :=
  let t18 := advanceData s (sitePC base 18) .x17 233472
  let t19 := advanceData t18 (sitePC base 19) .x17 233136
  let t20 := advanceData t19 (sitePC base 20) .x18 (v9 + 233136)
  let t21 := advanceData t20 (sitePC base 21) .x19 32
  t21

theorem requests_run {p : Placement} {s : Machine} {base stop v9 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 17))
    (arg9 : s.regs.get? .x9 = some v9) :
    BodyReplay base stop s (requestsTrace base) (requestsState base v9 s) ∧
      Kept s (requestsState base v9 s) := by
  let t18 := advanceData s (sitePC base 18) .x17 233472
  let t19 := advanceData t18 (sitePC base 19) .x17 233136
  let t20 := advanceData t19 (sitePC base 20) .x18 (v9 + 233136)
  let t21 := advanceData t20 (sitePC base 21) .x19 32
  have k18 : Kept s t18 := advance_kept (.refl s) _ _ _ rfl
  have k19 : Kept s t19 := advance_kept k18 _ _ _ rfl
  have k20 : Kept s t20 := advance_kept k19 _ _ _ rfl
  have k21 : Kept s t21 := advance_kept k20 _ _ _ rfl
  have r17 : BodyReplay base stop s [mark base 17] t18 := by
    have run := upper_register (region _ (.refl s) rfl) 17 pc
      57 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have r18 : BodyReplay base stop t18 [mark base 18] t19 := by
    have h17 : t18.regs.get? .x17 = some 233472 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k18 rfl) 18 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-336) 233472 rfl h17
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have r19 : BodyReplay base stop t19 [mark base 19] t20 := by
    have h9 : t19.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9))
    have h17 : t19.regs.get? .x17 = some 233136 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k19 rfl) 19 (read_put _ _ _)
      (.Regidx 17) (.Regidx 9) (.Regidx 18) v9 233136 rfl h9 h17
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  have r20 : BodyReplay base stop t20 [mark base 20] t21 := by
    have run := add_register_immediate (region _ k20 rfl) 20 (read_put _ _ _)
      (.Regidx 0) (.Regidx 19) (32) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  exact ⟨r17.append (r18.append (r19.append (r20))),k21⟩

def expiryTrace (base v18 : Address) := [observe (sitePC base 23) (siteAt 23) (v18 + 128#64)]

def expiryState (base word : Address) (s : Machine) :=
  let t24 := advanceData s (sitePC base 24) .x5 word
  t24

theorem expiry_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v18 + 128#64))
    (data : mappedBytes (view p s) (v18 + 128#64) 8 = word) :
    BodyReplay base stop s (expiryTrace base v18) (expiryState base word s) ∧
      Kept s (expiryState base word s) := by
  let t24 := advanceData s (sitePC base 24) .x5 word
  have k24 : Kept s t24 := advance_kept (.refl s) _ _ _ rfl
  have r23 : BodyReplay base stop s [observe (sitePC base 23) (siteAt 23) (v18 + 128#64)] t24 := by
    have addr : effectiveAddress s (siteAt 23) = (v18 + 128#64) := by
      change (s.regs.get? .x18).getD 0 + 128#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 23) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 23 pc (.Regidx 18) (.Regidx 5) 128 v18 rfl arg18 input
    have loaded : mappedBytes (view p s) (v18 + (128 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 23 24 _ rfl] at path
    exact path
  exact ⟨r23,k24⟩

def nextRequestTrace (base : Address) := [mark base 30,
  mark base 31]

def nextRequestState (base v18 v19 : Address) (s : Machine) :=
  let t31 := advanceData s (sitePC base 31) .x18 (v18 + 152)
  let t32 := advanceData t31 (sitePC base 32) .x19 (v19 + (-1))
  t32

theorem nextRequest_run {p : Placement} {s : Machine} {base stop v18 v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 30))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (nextRequestTrace base) (nextRequestState base v18 v19 s) ∧
      Kept s (nextRequestState base v18 v19 s) := by
  let t31 := advanceData s (sitePC base 31) .x18 (v18 + 152)
  let t32 := advanceData t31 (sitePC base 32) .x19 (v19 + (-1))
  have k31 : Kept s t31 := advance_kept (.refl s) _ _ _ rfl
  have k32 : Kept s t32 := advance_kept k31 _ _ _ rfl
  have r30 : BodyReplay base stop s [mark base 30] t31 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 30 pc
      (.Regidx 18) (.Regidx 18) (152) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have r31 : BodyReplay base stop t31 [mark base 31] t32 := by
    have h19 : t31.regs.get? .x19 = some v19 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg19)
    have run := add_register_immediate (region _ k31 rfl) 31 (read_put _ _ _)
      (.Regidx 19) (.Regidx 19) (-1) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  exact ⟨r30.append (r31),k32⟩

def checkTimeTrace (base v9 : Address) := [observe (sitePC base 33) (siteAt 33) (v9 + 160#64)]

def checkTimeState (base word : Address) (s : Machine) :=
  let t34 := advanceData s (sitePC base 34) .x5 word
  t34

theorem checkTime_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v9 + 160#64))
    (data : mappedBytes (view p s) (v9 + 160#64) 8 = word) :
    BodyReplay base stop s (checkTimeTrace base v9) (checkTimeState base word s) ∧
      Kept s (checkTimeState base word s) := by
  let t34 := advanceData s (sitePC base 34) .x5 word
  have k34 : Kept s t34 := advance_kept (.refl s) _ _ _ rfl
  have r33 : BodyReplay base stop s [observe (sitePC base 33) (siteAt 33) (v9 + 160#64)] t34 := by
    have addr : effectiveAddress s (siteAt 33) = (v9 + 160#64) := by
      change (s.regs.get? .x9).getD 0 + 160#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 33) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 33 pc (.Regidx 9) (.Regidx 5) 160 v9 rfl arg9 input
    have loaded : mappedBytes (view p s) (v9 + (160 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 33 34 _ rfl] at path
    exact path
  exact ⟨r33,k34⟩

def plusSecondTrace (base : Address) := [mark base 35]

def plusSecondState (base v20 : Address) (s : Machine) :=
  let t36 := advanceData s (sitePC base 36) .x5 (v20 + 1000)
  t36

theorem plusSecond_run {p : Placement} {s : Machine} {base stop v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (plusSecondTrace base) (plusSecondState base v20 s) ∧
      Kept s (plusSecondState base v20 s) := by
  let t36 := advanceData s (sitePC base 36) .x5 (v20 + 1000)
  have k36 : Kept s t36 := advance_kept (.refl s) _ _ _ rfl
  have r35 : BodyReplay base stop s [mark base 35] t36 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 35 pc
      (.Regidx 20) (.Regidx 5) (1000) v20 rfl arg20
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  exact ⟨r35,k36⟩

def saveCheckTrace (base v9 : Address) := [observe (sitePC base 36) (siteAt 36) (v9 + 160#64)]

def saveCheckState (p : Placement) (base v9 v5 : Address) (s : Machine) :=
  let t37 := storedWord p base 36 s (v9 + 160#64) v5
  t37

theorem saveCheck_run {p : Placement} {s : Machine} {base stop v9 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 36)) (v9 + 160#64) (p.physical (v9 + 160#64)))
    (aligned : (v9 + 160#64).toNat % 8 = 0) :
    BodyReplay base stop s (saveCheckTrace base v9) (saveCheckState p base v9 v5 s) := by
  let t37 := storedWord p base 36 s (v9 + 160#64) v5
  have r36 : BodyReplay base stop s [observe (sitePC base 36) (siteAt 36) (v9 + 160#64)] t37 := by
    have addr : effectiveAddress s (siteAt 36) = (v9 + 160#64) := by
      change (s.regs.get? .x9).getD 0 + 160#64 = _
      rw [arg9]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 36 pc (.Regidx 5) (.Regidx 9) 160 v9 v5 rfl arg9 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r36

def candidatesTrace (base : Address) := [mark base 37,
  mark base 38,
  mark base 39,
  mark base 40,
  mark base 41]

def candidatesState (base v9 : Address) (s : Machine) :=
  let t38 := advanceData s (sitePC base 38) .x17 4096
  let t39 := advanceData t38 (sitePC base 39) .x17 2096
  let t40 := advanceData t39 (sitePC base 40) .x18 (v9 + 2096)
  let t41 := advanceData t40 (sitePC base 41) .x19 442
  let t42 := advanceData t41 (sitePC base 42) .x21 0
  t42

theorem candidates_run {p : Placement} {s : Machine} {base stop v9 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (arg9 : s.regs.get? .x9 = some v9) :
    BodyReplay base stop s (candidatesTrace base) (candidatesState base v9 s) ∧
      Kept s (candidatesState base v9 s) := by
  let t38 := advanceData s (sitePC base 38) .x17 4096
  let t39 := advanceData t38 (sitePC base 39) .x17 2096
  let t40 := advanceData t39 (sitePC base 40) .x18 (v9 + 2096)
  let t41 := advanceData t40 (sitePC base 41) .x19 442
  let t42 := advanceData t41 (sitePC base 42) .x21 0
  have k38 : Kept s t38 := advance_kept (.refl s) _ _ _ rfl
  have k39 : Kept s t39 := advance_kept k38 _ _ _ rfl
  have k40 : Kept s t40 := advance_kept k39 _ _ _ rfl
  have k41 : Kept s t41 := advance_kept k40 _ _ _ rfl
  have k42 : Kept s t42 := advance_kept k41 _ _ _ rfl
  have r37 : BodyReplay base stop s [mark base 37] t38 := by
    have run := upper_register (region _ (.refl s) rfl) 37 pc
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have r38 : BodyReplay base stop t38 [mark base 38] t39 := by
    have h17 : t38.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k38 rfl) 38 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-2000) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have r39 : BodyReplay base stop t39 [mark base 39] t40 := by
    have h9 : t39.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9))
    have h17 : t39.regs.get? .x17 = some 2096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k39 rfl) 39 (read_put _ _ _)
      (.Regidx 17) (.Regidx 9) (.Regidx 18) v9 2096 rfl h9 h17
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have r40 : BodyReplay base stop t40 [mark base 40] t41 := by
    have run := add_register_immediate (region _ k40 rfl) 40 (read_put _ _ _)
      (.Regidx 0) (.Regidx 19) (442) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    have run := add_register_immediate (region _ k41 rfl) 41 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  exact ⟨r37.append (r38.append (r39.append (r40.append (r41)))),k42⟩

def nodeTimeTrace (base v18 : Address) := [observe (sitePC base 47) (siteAt 47) (v18 + 128#64)]

def nodeTimeState (base word : Address) (s : Machine) :=
  let t48 := advanceData s (sitePC base 48) .x5 word
  t48

theorem nodeTime_run {p : Placement} {s : Machine} {base stop v18 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 47))
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v18 + 128#64))
    (data : mappedBytes (view p s) (v18 + 128#64) 8 = word) :
    BodyReplay base stop s (nodeTimeTrace base v18) (nodeTimeState base word s) ∧
      Kept s (nodeTimeState base word s) := by
  let t48 := advanceData s (sitePC base 48) .x5 word
  have k48 : Kept s t48 := advance_kept (.refl s) _ _ _ rfl
  have r47 : BodyReplay base stop s [observe (sitePC base 47) (siteAt 47) (v18 + 128#64)] t48 := by
    have addr : effectiveAddress s (siteAt 47) = (v18 + 128#64) := by
      change (s.regs.get? .x18).getD 0 + 128#64 = _
      rw [arg18]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 47) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 47 pc (.Regidx 18) (.Regidx 5) 128 v18 rfl arg18 input
    have loaded : mappedBytes (view p s) (v18 + (128 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 47 48 _ rfl] at path
    exact path
  exact ⟨r47,k48⟩

def previousTrace (base v21 : Address) := [observe (sitePC base 50) (siteAt 50) (v21 + 128#64)]

def previousState (base word : Address) (s : Machine) :=
  let t51 := advanceData s (sitePC base 51) .x6 word
  t51

theorem previous_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 128#64))
    (data : mappedBytes (view p s) (v21 + 128#64) 8 = word) :
    BodyReplay base stop s (previousTrace base v21) (previousState base word s) ∧
      Kept s (previousState base word s) := by
  let t51 := advanceData s (sitePC base 51) .x6 word
  have k51 : Kept s t51 := advance_kept (.refl s) _ _ _ rfl
  have r50 : BodyReplay base stop s [observe (sitePC base 50) (siteAt 50) (v21 + 128#64)] t51 := by
    have addr : effectiveAddress s (siteAt 50) = (v21 + 128#64) := by
      change (s.regs.get? .x21).getD 0 + 128#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 50) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 50 pc (.Regidx 21) (.Regidx 6) 128 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (128 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 50 51 _ rfl] at path
    exact path
  exact ⟨r50,k51⟩

def rememberTrace (base : Address) := [mark base 52]

def rememberState (base v18 : Address) (s : Machine) :=
  let t53 := advanceData s (sitePC base 53) .x21 v18
  t53

theorem remember_run {p : Placement} {s : Machine} {base stop v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 52))
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (rememberTrace base) (rememberState base v18 s) ∧
      Kept s (rememberState base v18 s) := by
  let t53 := advanceData s (sitePC base 53) .x21 v18
  have k53 : Kept s t53 := advance_kept (.refl s) _ _ _ rfl
  have r52 : BodyReplay base stop s [mark base 52] t53 := by
    have run := move_register (region _ (.refl s) rfl) 52 pc
      (.Regidx 18) (.Regidx 21) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  exact ⟨r52,k53⟩

def nextPeerTrace (base : Address) := [mark base 53,
  mark base 54]

def nextPeerState (base v18 v19 : Address) (s : Machine) :=
  let t54 := advanceData s (sitePC base 54) .x18 (v18 + 448)
  let t55 := advanceData t54 (sitePC base 55) .x19 (v19 + (-1))
  t55

theorem nextPeer_run {p : Placement} {s : Machine} {base stop v18 v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (nextPeerTrace base) (nextPeerState base v18 v19 s) ∧
      Kept s (nextPeerState base v18 v19 s) := by
  let t54 := advanceData s (sitePC base 54) .x18 (v18 + 448)
  let t55 := advanceData t54 (sitePC base 55) .x19 (v19 + (-1))
  have k54 : Kept s t54 := advance_kept (.refl s) _ _ _ rfl
  have k55 : Kept s t55 := advance_kept k54 _ _ _ rfl
  have r53 : BodyReplay base stop s [mark base 53] t54 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 53 pc
      (.Regidx 18) (.Regidx 18) (448) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 53 54 _ rfl] at run
    exact run
  have r54 : BodyReplay base stop t54 [mark base 54] t55 := by
    have h19 : t54.regs.get? .x19 = some v19 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg19)
    have run := add_register_immediate (region _ k54 rfl) 54 (read_put _ _ _)
      (.Regidx 19) (.Regidx 19) (-1) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  exact ⟨r53.append (r54),k55⟩

def busyTrace (base : Address) := [mark base 64]

def busyState (base : Address) (s : Machine) :=
  let t65 := advanceData s (sitePC base 65) .x5 1
  t65

theorem busy_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64)) :
    BodyReplay base stop s (busyTrace base) (busyState base s) ∧
      Kept s (busyState base s) := by
  let t65 := advanceData s (sitePC base 65) .x5 1
  have k65 : Kept s t65 := advance_kept (.refl s) _ _ _ rfl
  have r64 : BodyReplay base stop s [mark base 64] t65 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 64 pc
      (.Regidx 0) (.Regidx 5) (1) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  exact ⟨r64,k65⟩

def addDelayTrace (base : Address) := [mark base 66,
  mark base 67,
  mark base 68]

def addDelayState (base v20 : Address) (s : Machine) :=
  let t67 := advanceData s (sitePC base 67) .x5 28672
  let t68 := advanceData t67 (sitePC base 68) .x5 30000
  let t69 := advanceData t68 (sitePC base 69) .x5 (30000 + v20)
  t69

theorem addDelay_run {p : Placement} {s : Machine} {base stop v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 66))
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (addDelayTrace base) (addDelayState base v20 s) ∧
      Kept s (addDelayState base v20 s) := by
  let t67 := advanceData s (sitePC base 67) .x5 28672
  let t68 := advanceData t67 (sitePC base 68) .x5 30000
  let t69 := advanceData t68 (sitePC base 69) .x5 (30000 + v20)
  have k67 : Kept s t67 := advance_kept (.refl s) _ _ _ rfl
  have k68 : Kept s t68 := advance_kept k67 _ _ _ rfl
  have k69 : Kept s t69 := advance_kept k68 _ _ _ rfl
  have r66 : BodyReplay base stop s [mark base 66] t67 := by
    have run := upper_register (region _ (.refl s) rfl) 66 pc
      7 (.Regidx 5) rfl
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have r67 : BodyReplay base stop t67 [mark base 67] t68 := by
    have h5 : t67.regs.get? .x5 = some 28672 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k67 rfl) 67 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) (1328) 28672 rfl h5
    rw [registerStep,fallPC,pc_add _ 67 68 _ rfl] at run
    exact run
  have r68 : BodyReplay base stop t68 [mark base 68] t69 := by
    have h5 : t68.regs.get? .x5 = some 30000 :=
      (advance_here _ _ _ _ (by decide))
    have h20 : t68.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20))
    have run := add_registers (region _ k68 rfl) 68 (read_put _ _ _)
      (.Regidx 20) (.Regidx 5) (.Regidx 5) 30000 v20 rfl h5 h20
    rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
    exact run
  exact ⟨r66.append (r67.append (r68)),k69⟩

def retryTrace (base v21 : Address) := [observe (sitePC base 69) (siteAt 69) (v21 + 128#64)]

def retryState (p : Placement) (base v21 v5 : Address) (s : Machine) :=
  let t70 := storedWord p base 69 s (v21 + 128#64) v5
  t70

theorem retry_run {p : Placement} {s : Machine} {base stop v21 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69))
    (arg21 : s.regs.get? .x21 = some v21)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 69)) (v21 + 128#64) (p.physical (v21 + 128#64)))
    (aligned : (v21 + 128#64).toNat % 8 = 0) :
    BodyReplay base stop s (retryTrace base v21) (retryState p base v21 v5 s) := by
  let t70 := storedWord p base 69 s (v21 + 128#64) v5
  have r69 : BodyReplay base stop s [observe (sitePC base 69) (siteAt 69) (v21 + 128#64)] t70 := by
    have addr : effectiveAddress s (siteAt 69) = (v21 + 128#64) := by
      change (s.regs.get? .x21).getD 0 + 128#64 = _
      rw [arg21]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 69 pc (.Regidx 5) (.Regidx 21) 128 v21 v5 rfl arg21 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r69

def refreshTimeTrace (base v9 : Address) := [observe (sitePC base 70) (siteAt 70) (v9 + 168#64)]

def refreshTimeState (base word : Address) (s : Machine) :=
  let t71 := advanceData s (sitePC base 71) .x5 word
  t71

theorem refreshTime_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 70))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v9 + 168#64))
    (data : mappedBytes (view p s) (v9 + 168#64) 8 = word) :
    BodyReplay base stop s (refreshTimeTrace base v9) (refreshTimeState base word s) ∧
      Kept s (refreshTimeState base word s) := by
  let t71 := advanceData s (sitePC base 71) .x5 word
  have k71 : Kept s t71 := advance_kept (.refl s) _ _ _ rfl
  have r70 : BodyReplay base stop s [observe (sitePC base 70) (siteAt 70) (v9 + 168#64)] t71 := by
    have addr : effectiveAddress s (siteAt 70) = (v9 + 168#64) := by
      change (s.regs.get? .x9).getD 0 + 168#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 70) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 70 pc (.Regidx 9) (.Regidx 5) 168 v9 rfl arg9 input
    have loaded : mappedBytes (view p s) (v9 + (168 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 70 71 _ rfl] at path
    exact path
  exact ⟨r70,k71⟩

def nextRefreshTrace (base : Address) := [mark base 73,
  mark base 74,
  mark base 75]

def nextRefreshState (base v20 : Address) (s : Machine) :=
  let t74 := advanceData s (sitePC base 74) .x5 1798144
  let t75 := advanceData t74 (sitePC base 75) .x5 1800000
  let t76 := advanceData t75 (sitePC base 76) .x5 (1800000 + v20)
  t76

theorem nextRefresh_run {p : Placement} {s : Machine} {base stop v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 73))
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (nextRefreshTrace base) (nextRefreshState base v20 s) ∧
      Kept s (nextRefreshState base v20 s) := by
  let t74 := advanceData s (sitePC base 74) .x5 1798144
  let t75 := advanceData t74 (sitePC base 75) .x5 1800000
  let t76 := advanceData t75 (sitePC base 76) .x5 (1800000 + v20)
  have k74 : Kept s t74 := advance_kept (.refl s) _ _ _ rfl
  have k75 : Kept s t75 := advance_kept k74 _ _ _ rfl
  have k76 : Kept s t76 := advance_kept k75 _ _ _ rfl
  have r73 : BodyReplay base stop s [mark base 73] t74 := by
    have run := upper_register (region _ (.refl s) rfl) 73 pc
      439 (.Regidx 5) rfl
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have r74 : BodyReplay base stop t74 [mark base 74] t75 := by
    have h5 : t74.regs.get? .x5 = some 1798144 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k74 rfl) 74 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) (1856) 1798144 rfl h5
    rw [registerStep,fallPC,pc_add _ 74 75 _ rfl] at run
    exact run
  have r75 : BodyReplay base stop t75 [mark base 75] t76 := by
    have h5 : t75.regs.get? .x5 = some 1800000 :=
      (advance_here _ _ _ _ (by decide))
    have h20 : t75.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20))
    have run := add_registers (region _ k75 rfl) 75 (read_put _ _ _)
      (.Regidx 20) (.Regidx 5) (.Regidx 5) 1800000 v20 rfl h5 h20
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  exact ⟨r73.append (r74.append (r75)),k76⟩

def writeRefreshTrace (base v9 : Address) := [observe (sitePC base 76) (siteAt 76) (v9 + 168#64)]

def writeRefreshState (p : Placement) (base v9 v5 : Address) (s : Machine) :=
  let t77 := storedWord p base 76 s (v9 + 168#64) v5
  t77

theorem writeRefresh_run {p : Placement} {s : Machine} {base stop v9 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 76)) (v9 + 168#64) (p.physical (v9 + 168#64)))
    (aligned : (v9 + 168#64).toNat % 8 = 0) :
    BodyReplay base stop s (writeRefreshTrace base v9) (writeRefreshState p base v9 v5 s) := by
  let t77 := storedWord p base 76 s (v9 + 168#64) v5
  have r76 : BodyReplay base stop s [observe (sitePC base 76) (siteAt 76) (v9 + 168#64)] t77 := by
    have addr : effectiveAddress s (siteAt 76) = (v9 + 168#64) := by
      change (s.regs.get? .x9).getD 0 + 168#64 = _
      rw [arg9]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 76 pc (.Regidx 5) (.Regidx 9) 168 v9 v5 rfl arg9 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r76

def lookupsTrace (base : Address) := [mark base 80,
  mark base 81,
  mark base 82,
  mark base 83]

def lookupsState (base v9 : Address) (s : Machine) :=
  let t81 := advanceData s (sitePC base 81) .x17 237568
  let t82 := advanceData t81 (sitePC base 82) .x17 238000
  let t83 := advanceData t82 (sitePC base 83) .x18 (v9 + 238000)
  let t84 := advanceData t83 (sitePC base 84) .x19 4
  t84

theorem lookups_run {p : Placement} {s : Machine} {base stop v9 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (arg9 : s.regs.get? .x9 = some v9) :
    BodyReplay base stop s (lookupsTrace base) (lookupsState base v9 s) ∧
      Kept s (lookupsState base v9 s) := by
  let t81 := advanceData s (sitePC base 81) .x17 237568
  let t82 := advanceData t81 (sitePC base 82) .x17 238000
  let t83 := advanceData t82 (sitePC base 83) .x18 (v9 + 238000)
  let t84 := advanceData t83 (sitePC base 84) .x19 4
  have k81 : Kept s t81 := advance_kept (.refl s) _ _ _ rfl
  have k82 : Kept s t82 := advance_kept k81 _ _ _ rfl
  have k83 : Kept s t83 := advance_kept k82 _ _ _ rfl
  have k84 : Kept s t84 := advance_kept k83 _ _ _ rfl
  have r80 : BodyReplay base stop s [mark base 80] t81 := by
    have run := upper_register (region _ (.refl s) rfl) 80 pc
      58 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have r81 : BodyReplay base stop t81 [mark base 81] t82 := by
    have h17 : t81.regs.get? .x17 = some 237568 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k81 rfl) 81 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (432) 237568 rfl h17
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  have r82 : BodyReplay base stop t82 [mark base 82] t83 := by
    have h9 : t82.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9))
    have h17 : t82.regs.get? .x17 = some 238000 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k82 rfl) 82 (read_put _ _ _)
      (.Regidx 17) (.Regidx 9) (.Regidx 18) v9 238000 rfl h9 h17
    rw [registerStep,fallPC,pc_add _ 82 83 _ rfl] at run
    exact run
  have r83 : BodyReplay base stop t83 [mark base 83] t84 := by
    have run := add_register_immediate (region _ k83 rfl) 83 (read_put _ _ _)
      (.Regidx 0) (.Regidx 19) (4) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 83 84 _ rfl] at run
    exact run
  exact ⟨r80.append (r81.append (r82.append (r83))),k84⟩

def nextLookupTrace (base : Address) := [mark base 87,
  mark base 88]

def nextLookupState (base v18 v19 : Address) (s : Machine) :=
  let t88 := advanceData s (sitePC base 88) .x18 (v18 + 1848)
  let t89 := advanceData t88 (sitePC base 89) .x19 (v19 + (-1))
  t89

theorem nextLookup_run {p : Placement} {s : Machine} {base stop v18 v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 87))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (nextLookupTrace base) (nextLookupState base v18 v19 s) ∧
      Kept s (nextLookupState base v18 v19 s) := by
  let t88 := advanceData s (sitePC base 88) .x18 (v18 + 1848)
  let t89 := advanceData t88 (sitePC base 89) .x19 (v19 + (-1))
  have k88 : Kept s t88 := advance_kept (.refl s) _ _ _ rfl
  have k89 : Kept s t89 := advance_kept k88 _ _ _ rfl
  have r87 : BodyReplay base stop s [mark base 87] t88 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 87 pc
      (.Regidx 18) (.Regidx 18) (1848) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 87 88 _ rfl] at run
    exact run
  have r88 : BodyReplay base stop t88 [mark base 88] t89 := by
    have h19 : t88.regs.get? .x19 = some v19 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg19)
    have run := add_register_immediate (region _ k88 rfl) 88 (read_put _ _ _)
      (.Regidx 19) (.Regidx 19) (-1) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  exact ⟨r87.append (r88),k89⟩

end Discv5.Timers.RISCV64
