import Proofs.Discv5OnNodesRISCV64Cells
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

def selectRequestTrace (base : Address) := [mark base 42,
  mark base 43]

def selectRequestState (base v10 : Address) (s : Machine) :=
  let t43 := advanceData s (sitePC base 43) .x9 v10
  let t44 := advanceData t43 (sitePC base 44) .x21 0
  t44

theorem selectRequest_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (selectRequestTrace base) (selectRequestState base v10 s) ∧
      Kept s (selectRequestState base v10 s) := by
  let t43 := advanceData s (sitePC base 43) .x9 v10
  let t44 := advanceData t43 (sitePC base 44) .x21 0
  have k43 : Kept s t43 := advance_kept (.refl s) _ _ _ rfl
  have k44 : Kept s t44 := advance_kept k43 _ _ _ rfl
  have r42 : BodyReplay base stop s [mark base 42] t43 := by
    have run := move_register (region _ (.refl s) rfl) 42 pc
      (.Regidx 10) (.Regidx 9) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have r43 : BodyReplay base stop t43 [mark base 43] t44 := by
    have run := add_register_immediate (region _ k43 rfl) 43 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  exact ⟨r42.append (r43),k44⟩

def getStateTrace (base v26 : Address) := [observe (sitePC base 50) (siteAt 50) (v26 + 8#64)]

def getStateState (base word : Address) (s : Machine) :=
  let t51 := advanceData s (sitePC base 51) .x6 word
  t51

theorem getState_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 8#64))
    (data : mappedBytes (view p s) (v26 + 8#64) 8 = word) :
    BodyReplay base stop s (getStateTrace base v26) (getStateState base word s) ∧
      Kept s (getStateState base word s) := by
  let t51 := advanceData s (sitePC base 51) .x6 word
  have k51 : Kept s t51 := advance_kept (.refl s) _ _ _ rfl
  have r50 : BodyReplay base stop s [observe (sitePC base 50) (siteAt 50) (v26 + 8#64)] t51 := by
    have addr : effectiveAddress s (siteAt 50) = (v26 + 8#64) := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 50) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 50 pc (.Regidx 26) (.Regidx 6) 8 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 50 51 _ rfl] at path
    exact path
  exact ⟨r50,k51⟩

def lookupBaseTrace (base : Address) := [mark base 51,
  mark base 52,
  mark base 53,
  mark base 54]

def lookupBaseState (base v6 v5 : Address) (s : Machine) :=
  let t52 := advanceData s (sitePC base 52) .x17 237568
  let t53 := advanceData t52 (sitePC base 53) .x17 238000
  let t54 := advanceData t53 (sitePC base 54) .x6 (v6 + 238000)
  let t55 := advanceData t54 (sitePC base 55) .x5 (v5 + (v6 + 238000))
  t55

theorem lookupBase_run {p : Placement} {s : Machine} {base stop v6 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg6 : s.regs.get? .x6 = some v6)
    (arg5 : s.regs.get? .x5 = some v5) :
    BodyReplay base stop s (lookupBaseTrace base) (lookupBaseState base v6 v5 s) ∧
      Kept s (lookupBaseState base v6 v5 s) := by
  let t52 := advanceData s (sitePC base 52) .x17 237568
  let t53 := advanceData t52 (sitePC base 53) .x17 238000
  let t54 := advanceData t53 (sitePC base 54) .x6 (v6 + 238000)
  let t55 := advanceData t54 (sitePC base 55) .x5 (v5 + (v6 + 238000))
  have k52 : Kept s t52 := advance_kept (.refl s) _ _ _ rfl
  have k53 : Kept s t53 := advance_kept k52 _ _ _ rfl
  have k54 : Kept s t54 := advance_kept k53 _ _ _ rfl
  have k55 : Kept s t55 := advance_kept k54 _ _ _ rfl
  have r51 : BodyReplay base stop s [mark base 51] t52 := by
    have run := upper_register (region _ (.refl s) rfl) 51 pc
      58 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have r52 : BodyReplay base stop t52 [mark base 52] t53 := by
    have h17 : t52.regs.get? .x17 = some 237568 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k52 rfl) 52 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (432) 237568 rfl h17
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have r53 : BodyReplay base stop t53 [mark base 53] t54 := by
    have h6 : t53.regs.get? .x6 = some v6 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg6))
    have h17 : t53.regs.get? .x17 = some 238000 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k53 rfl) 53 (read_put _ _ _)
      (.Regidx 17) (.Regidx 6) (.Regidx 6) v6 238000 rfl h6 h17
    rw [registerStep,fallPC,pc_add _ 53 54 _ rfl] at run
    exact run
  have r54 : BodyReplay base stop t54 [mark base 54] t55 := by
    have h5 : t54.regs.get? .x5 = some v5 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg5)))
    have h6 : t54.regs.get? .x6 = some (v6 + 238000) :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k54 rfl) 54 (read_put _ _ _)
      (.Regidx 6) (.Regidx 5) (.Regidx 5) v5 (v6 + 238000) rfl h5 h6
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  exact ⟨r51.append (r52.append (r53.append (r54))),k55⟩

def activeLookupTrace (base v5 : Address) := [observe (sitePC base 55) (siteAt 55) (v5 + 32#64)]

def activeLookupState (base word : Address) (s : Machine) :=
  let t56 := advanceData s (sitePC base 56) .x6 word
  t56

theorem activeLookup_run {p : Placement} {s : Machine} {base stop v5 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v5 + 32#64))
    (data : mappedBytes (view p s) (v5 + 32#64) 8 = word) :
    BodyReplay base stop s (activeLookupTrace base v5) (activeLookupState base word s) ∧
      Kept s (activeLookupState base word s) := by
  let t56 := advanceData s (sitePC base 56) .x6 word
  have k56 : Kept s t56 := advance_kept (.refl s) _ _ _ rfl
  have r55 : BodyReplay base stop s [observe (sitePC base 55) (siteAt 55) (v5 + 32#64)] t56 := by
    have addr : effectiveAddress s (siteAt 55) = (v5 + 32#64) := by
      change (s.regs.get? .x5).getD 0 + 32#64 = _
      rw [arg5]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 55) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 55 pc (.Regidx 5) (.Regidx 6) 32 v5 rfl arg5 input
    have loaded : mappedBytes (view p s) (v5 + (32 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 55 56 _ rfl] at path
    exact path
  exact ⟨r55,k56⟩

def keepLookupTrace (base : Address) := [mark base 57]

def keepLookupState (base v5 : Address) (s : Machine) :=
  let t58 := advanceData s (sitePC base 58) .x21 v5
  t58

theorem keepLookup_run {p : Placement} {s : Machine} {base stop v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (arg5 : s.regs.get? .x5 = some v5) :
    BodyReplay base stop s (keepLookupTrace base) (keepLookupState base v5 s) ∧
      Kept s (keepLookupState base v5 s) := by
  let t58 := advanceData s (sitePC base 58) .x21 v5
  have k58 : Kept s t58 := advance_kept (.refl s) _ _ _ rfl
  have r57 : BodyReplay base stop s [mark base 57] t58 := by
    have run := move_register (region _ (.refl s) rfl) 57 pc
      (.Regidx 5) (.Regidx 21) v5 rfl arg5
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  exact ⟨r57,k58⟩

def makeHeaderTrace (base : Address) := [mark base 58,
  mark base 59,
  mark base 60]

def makeHeaderState (base v26 : Address) (s : Machine) :=
  let t59 := advanceData s (sitePC base 59) .x17 24576
  let t60 := advanceData t59 (sitePC base 60) .x17 23776
  let t61 := advanceData t60 (sitePC base 61) .x20 (v26 + 23776)
  t61

theorem makeHeader_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 58))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (makeHeaderTrace base) (makeHeaderState base v26 s) ∧
      Kept s (makeHeaderState base v26 s) := by
  let t59 := advanceData s (sitePC base 59) .x17 24576
  let t60 := advanceData t59 (sitePC base 60) .x17 23776
  let t61 := advanceData t60 (sitePC base 61) .x20 (v26 + 23776)
  have k59 : Kept s t59 := advance_kept (.refl s) _ _ _ rfl
  have k60 : Kept s t60 := advance_kept k59 _ _ _ rfl
  have k61 : Kept s t61 := advance_kept k60 _ _ _ rfl
  have r58 : BodyReplay base stop s [mark base 58] t59 := by
    have run := upper_register (region _ (.refl s) rfl) 58 pc
      6 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have r59 : BodyReplay base stop t59 [mark base 59] t60 := by
    have h17 : t59.regs.get? .x17 = some 24576 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k59 rfl) 59 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-800) 24576 rfl h17
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have r60 : BodyReplay base stop t60 [mark base 60] t61 := by
    have h26 : t60.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t60.regs.get? .x17 = some 23776 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k60 rfl) 60 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 20) v26 23776 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  exact ⟨r58.append (r59.append (r60)),k61⟩

def readOffsetTrace (base v20 : Address) := [observe (sitePC base 61) (siteAt 61) (v20 + 8#64)]

def readOffsetState (base word : Address) (s : Machine) :=
  let t62 := advanceData s (sitePC base 62) .x5 word
  t62

theorem readOffset_run {p : Placement} {s : Machine} {base stop v20 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 61))
    (arg20 : s.regs.get? .x20 = some v20)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v20 + 8#64))
    (data : mappedBytes (view p s) (v20 + 8#64) 8 = word) :
    BodyReplay base stop s (readOffsetTrace base v20) (readOffsetState base word s) ∧
      Kept s (readOffsetState base word s) := by
  let t62 := advanceData s (sitePC base 62) .x5 word
  have k62 : Kept s t62 := advance_kept (.refl s) _ _ _ rfl
  have r61 : BodyReplay base stop s [observe (sitePC base 61) (siteAt 61) (v20 + 8#64)] t62 := by
    have addr : effectiveAddress s (siteAt 61) = (v20 + 8#64) := by
      change (s.regs.get? .x20).getD 0 + 8#64 = _
      rw [arg20]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 61) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 61 pc (.Regidx 20) (.Regidx 5) 8 v20 rfl arg20 input
    have loaded : mappedBytes (view p s) (v20 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 61 62 _ rfl] at path
    exact path
  exact ⟨r61,k62⟩

def originTrace (base : Address) := [mark base 62,
  mark base 63,
  mark base 64]

def originState (base v20 v5 v22 : Address) (s : Machine) :=
  let t63 := advanceData s (sitePC base 63) .x20 (v20 + v5)
  let t64 := advanceData t63 (sitePC base 64) .x18 (v22 - (v20 + v5))
  let t65 := advanceData t64 (sitePC base 65) .x18 ((v22 - (v20 + v5)) >>> 5)
  t65

theorem origin_run {p : Placement} {s : Machine} {base stop v20 v5 v22 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (arg20 : s.regs.get? .x20 = some v20)
    (arg5 : s.regs.get? .x5 = some v5)
    (arg22 : s.regs.get? .x22 = some v22) :
    BodyReplay base stop s (originTrace base) (originState base v20 v5 v22 s) ∧
      Kept s (originState base v20 v5 v22 s) := by
  let t63 := advanceData s (sitePC base 63) .x20 (v20 + v5)
  let t64 := advanceData t63 (sitePC base 64) .x18 (v22 - (v20 + v5))
  let t65 := advanceData t64 (sitePC base 65) .x18 ((v22 - (v20 + v5)) >>> 5)
  have k63 : Kept s t63 := advance_kept (.refl s) _ _ _ rfl
  have k64 : Kept s t64 := advance_kept k63 _ _ _ rfl
  have k65 : Kept s t65 := advance_kept k64 _ _ _ rfl
  have r62 : BodyReplay base stop s [mark base 62] t63 := by
    have run := add_registers (region _ (.refl s) rfl) 62 pc
      (.Regidx 5) (.Regidx 20) (.Regidx 20) v20 v5 rfl arg20 arg5
    rw [registerStep,fallPC,pc_add _ 62 63 _ rfl] at run
    exact run
  have r63 : BodyReplay base stop t63 [mark base 63] t64 := by
    have h22 : t63.regs.get? .x22 = some v22 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg22)
    have h20 : t63.regs.get? .x20 = some (v20 + v5) :=
      (advance_here _ _ _ _ (by decide))
    have run := subtract_registers (region _ k63 rfl) 63 (read_put _ _ _)
      (.Regidx 20) (.Regidx 22) (.Regidx 18) v22 (v20 + v5) rfl h22 h20
    rw [registerStep,fallPC,pc_add _ 63 64 _ rfl] at run
    exact run
  have r64 : BodyReplay base stop t64 [mark base 64] t65 := by
    have h18 : t64.regs.get? .x18 = some (v22 - (v20 + v5)) :=
      (advance_here _ _ _ _ (by decide))
    have run := shift_right_five (region _ k64 rfl) 64 (read_put _ _ _)
      (.Regidx 18) (.Regidx 18) (v22 - (v20 + v5)) rfl h18
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  exact ⟨r62.append (r63.append (r64)),k65⟩

def readSpanTrace (base v22 : Address) := [observe (sitePC base 65) (siteAt 65) (v22 + 24#64)]

def readSpanState (base word : Address) (s : Machine) :=
  let t66 := advanceData s (sitePC base 66) .x19 word
  t66

theorem readSpan_run {p : Placement} {s : Machine} {base stop v22 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (arg22 : s.regs.get? .x22 = some v22)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v22 + 24#64))
    (data : mappedBytes (view p s) (v22 + 24#64) 8 = word) :
    BodyReplay base stop s (readSpanTrace base v22) (readSpanState base word s) ∧
      Kept s (readSpanState base word s) := by
  let t66 := advanceData s (sitePC base 66) .x19 word
  have k66 : Kept s t66 := advance_kept (.refl s) _ _ _ rfl
  have r65 : BodyReplay base stop s [observe (sitePC base 65) (siteAt 65) (v22 + 24#64)] t66 := by
    have addr : effectiveAddress s (siteAt 65) = (v22 + 24#64) := by
      change (s.regs.get? .x22).getD 0 + 24#64 = _
      rw [arg22]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 65) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 65 pc (.Regidx 22) (.Regidx 19) 24 v22 rfl arg22 input
    have loaded : mappedBytes (view p s) (v22 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 65 66 _ rfl] at path
    exact path
  exact ⟨r65,k66⟩

def getLimitTrace (base : Address) := [mark base 66,
  mark base 67]

def getLimitState (base v19 v18 : Address) (s : Machine) :=
  let t67 := advanceData s (sitePC base 67) .x19 (v19 + v18)
  let t68 := advanceData t67 (sitePC base 68) .x18 (v18 + 1)
  t68

theorem getLimit_run {p : Placement} {s : Machine} {base stop v19 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 66))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (getLimitTrace base) (getLimitState base v19 v18 s) ∧
      Kept s (getLimitState base v19 v18 s) := by
  let t67 := advanceData s (sitePC base 67) .x19 (v19 + v18)
  let t68 := advanceData t67 (sitePC base 68) .x18 (v18 + 1)
  have k67 : Kept s t67 := advance_kept (.refl s) _ _ _ rfl
  have k68 : Kept s t68 := advance_kept k67 _ _ _ rfl
  have r66 : BodyReplay base stop s [mark base 66] t67 := by
    have run := add_registers (region _ (.refl s) rfl) 66 pc
      (.Regidx 18) (.Regidx 19) (.Regidx 19) v19 v18 rfl arg19 arg18
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have r67 : BodyReplay base stop t67 [mark base 67] t68 := by
    have h18 : t67.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18)
    have run := add_register_immediate (region _ k67 rfl) 67 (read_put _ _ _)
      (.Regidx 18) (.Regidx 18) (1) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 67 68 _ rfl] at run
    exact run
  exact ⟨r66.append (r67),k68⟩

def getChildTrace (base : Address) := [mark base 69,
  mark base 70]

def getChildState (base v18 v20 : Address) (s : Machine) :=
  let t70 := advanceData s (sitePC base 70) .x22 (v18 <<< 5)
  let t71 := advanceData t70 (sitePC base 71) .x22 ((v18 <<< 5) + v20)
  t71

theorem getChild_run {p : Placement} {s : Machine} {base stop v18 v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (getChildTrace base) (getChildState base v18 v20 s) ∧
      Kept s (getChildState base v18 v20 s) := by
  let t70 := advanceData s (sitePC base 70) .x22 (v18 <<< 5)
  let t71 := advanceData t70 (sitePC base 71) .x22 ((v18 <<< 5) + v20)
  have k70 : Kept s t70 := advance_kept (.refl s) _ _ _ rfl
  have k71 : Kept s t71 := advance_kept k70 _ _ _ rfl
  have r69 : BodyReplay base stop s [mark base 69] t70 := by
    have run := shift_left_5 (region _ (.refl s) rfl) 69 pc
      (.Regidx 18) (.Regidx 22) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 69 70 _ rfl] at run
    exact run
  have r70 : BodyReplay base stop t70 [mark base 70] t71 := by
    have h22 : t70.regs.get? .x22 = some (v18 <<< 5) :=
      (advance_here _ _ _ _ (by decide))
    have h20 : t70.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20)
    have run := add_registers (region _ k70 rfl) 70 (read_put _ _ _)
      (.Regidx 20) (.Regidx 22) (.Regidx 22) (v18 <<< 5) v20 rfl h22 h20
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  exact ⟨r69.append (r70),k71⟩

def childSpanTrace (base v22 : Address) := [observe (sitePC base 71) (siteAt 71) (v22 + 24#64),
  mark base 72]

def childSpanState (base word v18 : Address) (s : Machine) :=
  let t72 := advanceData s (sitePC base 72) .x5 word
  let t73 := advanceData t72 (sitePC base 73) .x18 (v18 + word)
  t73

theorem childSpan_run {p : Placement} {s : Machine} {base stop v22 word v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 71))
    (arg22 : s.regs.get? .x22 = some v22)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v22 + 24#64))
    (data : mappedBytes (view p s) (v22 + 24#64) 8 = word)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (childSpanTrace base v22) (childSpanState base word v18 s) ∧
      Kept s (childSpanState base word v18 s) := by
  let t72 := advanceData s (sitePC base 72) .x5 word
  let t73 := advanceData t72 (sitePC base 73) .x18 (v18 + word)
  have k72 : Kept s t72 := advance_kept (.refl s) _ _ _ rfl
  have k73 : Kept s t73 := advance_kept k72 _ _ _ rfl
  have r71 : BodyReplay base stop s [observe (sitePC base 71) (siteAt 71) (v22 + 24#64)] t72 := by
    have addr : effectiveAddress s (siteAt 71) = (v22 + 24#64) := by
      change (s.regs.get? .x22).getD 0 + 24#64 = _
      rw [arg22]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 71) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 71 pc (.Regidx 22) (.Regidx 5) 24 v22 rfl arg22 input
    have loaded : mappedBytes (view p s) (v22 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 71 72 _ rfl] at path
    exact path
  have r72 : BodyReplay base stop t72 [mark base 72] t73 := by
    have h18 : t72.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18)
    have h5 : t72.regs.get? .x5 = some word :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k72 rfl) 72 (read_put _ _ _)
      (.Regidx 5) (.Regidx 18) (.Regidx 18) v18 word rfl h18 h5
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  exact ⟨r71.append (r72),k73⟩

def repeatChildTrace (base : Address) := [mark base 93]

def repeatChildState (base : Address) (s : Machine) :=
  let t79 := branchState s (sitePC base 68)
  t79

theorem repeatChild_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 93)) :
    BodyReplay base stop s (repeatChildTrace base) (repeatChildState base s) ∧
      Kept s (repeatChildState base s) := by
  let t79 := branchState s (sitePC base 68)
  have k79 : Kept s t79 := kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl
  have r78 : BodyReplay base stop s [mark base 93] t79 := by
    have next := region _ (kept_put (.refl s) .nextPC (fallPC base 93) rfl) rfl
    exact jumpAt (region _ (.refl s) rfl) 93 68 pc (-58) rfl rfl next.compressed
  exact ⟨r78,k79⟩

def fiveTrace (base : Address) := [mark base 96]

def fiveState (base : Address) (s : Machine) :=
  let t82 := advanceData s (sitePC base 97) .x5 5
  t82

theorem five_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 96)) :
    BodyReplay base stop s (fiveTrace base) (fiveState base s) ∧
      Kept s (fiveState base s) := by
  let t82 := advanceData s (sitePC base 97) .x5 5
  have k82 : Kept s t82 := advance_kept (.refl s) _ _ _ rfl
  have r81 : BodyReplay base stop s [mark base 96] t82 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 96 pc
      (.Regidx 0) (.Regidx 5) (5) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 96 97 _ rfl] at run
    exact run
  exact ⟨r81,k82⟩

def chooseTotalTrace (base : Address) := [mark base 98]

def chooseTotalState (base v23 : Address) (s : Machine) :=
  let t84 := advanceData s (sitePC base 99) .x5 v23
  t84

theorem chooseTotal_run {p : Placement} {s : Machine} {base stop v23 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 98))
    (arg23 : s.regs.get? .x23 = some v23) :
    BodyReplay base stop s (chooseTotalTrace base) (chooseTotalState base v23 s) ∧
      Kept s (chooseTotalState base v23 s) := by
  let t84 := advanceData s (sitePC base 99) .x5 v23
  have k84 : Kept s t84 := advance_kept (.refl s) _ _ _ rfl
  have r83 : BodyReplay base stop s [mark base 98] t84 := by
    have run := move_register (region _ (.refl s) rfl) 98 pc
      (.Regidx 23) (.Regidx 5) v23 rfl arg23
    rw [registerStep,fallPC,pc_add _ 98 99 _ rfl] at run
    exact run
  exact ⟨r83,k84⟩

def oneTrace (base : Address) := [mark base 100]

def oneState (base : Address) (s : Machine) :=
  let t86 := advanceData s (sitePC base 101) .x5 1
  t86

theorem one_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 100)) :
    BodyReplay base stop s (oneTrace base) (oneState base s) ∧
      Kept s (oneState base s) := by
  let t86 := advanceData s (sitePC base 101) .x5 1
  have k86 : Kept s t86 := advance_kept (.refl s) _ _ _ rfl
  have r85 : BodyReplay base stop s [mark base 100] t86 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 100 pc
      (.Regidx 0) (.Regidx 5) (1) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 100 101 _ rfl] at run
    exact run
  exact ⟨r85,k86⟩

def countTrace (base : Address) := [mark base 103]

def countState (base v6 : Address) (s : Machine) :=
  let t89 := advanceData s (sitePC base 104) .x6 (v6 + 1)
  t89

theorem count_run {p : Placement} {s : Machine} {base stop v6 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 103))
    (arg6 : s.regs.get? .x6 = some v6) :
    BodyReplay base stop s (countTrace base) (countState base v6 s) ∧
      Kept s (countState base v6 s) := by
  let t89 := advanceData s (sitePC base 104) .x6 (v6 + 1)
  have k89 : Kept s t89 := advance_kept (.refl s) _ _ _ rfl
  have r88 : BodyReplay base stop s [mark base 103] t89 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 103 pc
      (.Regidx 6) (.Regidx 6) (1) v6 rfl arg6
    rw [registerStep,fallPC,pc_add _ 103 104 _ rfl] at run
    exact run
  exact ⟨r88,k89⟩

def afterEndTrace (base : Address) := [mark base 110]

def afterEndState (base : Address) (s : Machine) :=
  let t96 := branchState s (sitePC base 114)
  t96

theorem afterEnd_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 110)) :
    BodyReplay base stop s (afterEndTrace base) (afterEndState base s) ∧
      Kept s (afterEndState base s) := by
  let t96 := branchState s (sitePC base 114)
  have k96 : Kept s t96 := kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl
  have r95 : BodyReplay base stop s [mark base 110] t96 := by
    have next := region _ (kept_put (.refl s) .nextPC (fallPC base 110) rfl) rfl
    exact jumpAt (region _ (.refl s) rfl) 110 114 pc (14) rfl rfl next.compressed
  exact ⟨r95,k96⟩

def readNowTrace (base v26 : Address) := [observe (sitePC base 111) (siteAt 111) (v26 + 24#64)]

def readNowState (base word : Address) (s : Machine) :=
  let t97 := advanceData s (sitePC base 112) .x5 word
  t97

theorem readNow_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 111))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 24#64))
    (data : mappedBytes (view p s) (v26 + 24#64) 8 = word) :
    BodyReplay base stop s (readNowTrace base v26) (readNowState base word s) ∧
      Kept s (readNowState base word s) := by
  let t97 := advanceData s (sitePC base 112) .x5 word
  have k97 : Kept s t97 := advance_kept (.refl s) _ _ _ rfl
  have r96 : BodyReplay base stop s [observe (sitePC base 111) (siteAt 111) (v26 + 24#64)] t97 := by
    have addr : effectiveAddress s (siteAt 111) = (v26 + 24#64) := by
      change (s.regs.get? .x26).getD 0 + 24#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 111) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 111 pc (.Regidx 26) (.Regidx 5) 24 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 111 112 _ rfl] at path
    exact path
  exact ⟨r96,k97⟩

def addSecondTrace (base : Address) := [mark base 112]

def addSecondState (base v5 : Address) (s : Machine) :=
  let t98 := advanceData s (sitePC base 113) .x5 (v5 + 1000)
  t98

theorem addSecond_run {p : Placement} {s : Machine} {base stop v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 112))
    (arg5 : s.regs.get? .x5 = some v5) :
    BodyReplay base stop s (addSecondTrace base) (addSecondState base v5 s) ∧
      Kept s (addSecondState base v5 s) := by
  let t98 := advanceData s (sitePC base 113) .x5 (v5 + 1000)
  have k98 : Kept s t98 := advance_kept (.refl s) _ _ _ rfl
  have r97 : BodyReplay base stop s [mark base 112] t98 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 112 pc
      (.Regidx 5) (.Regidx 5) (1000) v5 rfl arg5
    rw [registerStep,fallPC,pc_add _ 112 113 _ rfl] at run
    exact run
  exact ⟨r97,k98⟩

def extendDeadlineTrace (base v9 : Address) := [observe (sitePC base 113) (siteAt 113) (v9 + 128#64)]

def extendDeadlineState (p : Placement) (base v9 v5 : Address) (s : Machine) :=
  let t99 := storedWord p base 113 s (v9 + 128#64) v5
  t99

theorem extendDeadline_run {p : Placement} {s : Machine} {base stop v9 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 113))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 113)) (v9 + 128#64) (p.physical (v9 + 128#64)))
    (aligned : (v9 + 128#64).toNat % 8 = 0) :
    BodyReplay base stop s (extendDeadlineTrace base v9) (extendDeadlineState p base v9 v5 s) := by
  let t99 := storedWord p base 113 s (v9 + 128#64) v5
  have r98 : BodyReplay base stop s [observe (sitePC base 113) (siteAt 113) (v9 + 128#64)] t99 := by
    have addr : effectiveAddress s (siteAt 113) = (v9 + 128#64) := by
      change (s.regs.get? .x9).getD 0 + 128#64 = _
      rw [arg9]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 113 pc (.Regidx 5) (.Regidx 9) 128 v9 v5 rfl arg9 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r98

end Discv5.OnNodes.RISCV64
