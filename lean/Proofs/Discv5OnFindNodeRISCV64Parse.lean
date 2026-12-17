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

def readKindTrace (base v10 : Address) := [mark base 18,
  observe (sitePC base 19) (siteAt 19) (v10 + 0#64)]

def readKindState (base v10 word : Address) (s : Machine) :=
  let t19 := advanceData s (sitePC base 19) .x9 v10
  let t20 := advanceData t19 (sitePC base 20) .x5 word
  t20

theorem readKind_run {p : Placement} {s : Machine} {base stop v10 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 18))
    (arg10 : s.regs.get? .x10 = some v10)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v10 + 0#64))
    (data : mappedBytes (view p s) (v10 + 0#64) 8 = word) :
    BodyReplay base stop s (readKindTrace base v10) (readKindState base v10 word s) ∧
      Kept s (readKindState base v10 word s) := by
  let t19 := advanceData s (sitePC base 19) .x9 v10
  let t20 := advanceData t19 (sitePC base 20) .x5 word
  have k19 : Kept s t19 := advance_kept (.refl s) _ _ _ rfl
  have k20 : Kept s t20 := advance_kept k19 _ _ _ rfl
  have r18 : BodyReplay base stop s [mark base 18] t19 := by
    have run := move_register (region _ (.refl s) rfl) 18 pc
      (.Regidx 10) (.Regidx 9) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have r19 : BodyReplay base stop t19 [observe (sitePC base 19) (siteAt 19) (v10 + 0#64)] t20 := by
    have h9 : t19.regs.get? .x9 = some v10 :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t19 (siteAt 19) = (v10 + 0#64) := by
      change (t19.regs.get? .x9).getD 0 + 0#64 = _
      rw [h9]
      rfl
    have input := grant _ (kept_put k19 .nextPC (fallPC base 19) rfl) rfl
    have path := load_dword (region _ k19 rfl) 19 (read_put _ _ _) (.Regidx 9) (.Regidx 5) 0 v10 rfl h9 input
    have loaded : mappedBytes (view p t19) (v10 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 19 20 _ rfl] at path
    exact path
  exact ⟨r18.append (r19),k20⟩

def listOriginTrace (base v26 : Address) := [mark base 22,
  mark base 23,
  mark base 24,
  observe (sitePC base 25) (siteAt 25) ((v26 + 23776) + 8#64),
  mark base 26]

def listOriginState (base v26 word : Address) (s : Machine) :=
  let t23 := advanceData s (sitePC base 23) .x17 24576
  let t24 := advanceData t23 (sitePC base 24) .x17 23776
  let t25 := advanceData t24 (sitePC base 25) .x25 (v26 + 23776)
  let t26 := advanceData t25 (sitePC base 26) .x5 word
  let t27 := advanceData t26 (sitePC base 27) .x25 ((v26 + 23776) + word)
  t27

theorem listOrigin_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((v26 + 23776) + 8#64))
    (data : mappedBytes (view p s) ((v26 + 23776) + 8#64) 8 = word) :
    BodyReplay base stop s (listOriginTrace base v26) (listOriginState base v26 word s) ∧
      Kept s (listOriginState base v26 word s) := by
  let t23 := advanceData s (sitePC base 23) .x17 24576
  let t24 := advanceData t23 (sitePC base 24) .x17 23776
  let t25 := advanceData t24 (sitePC base 25) .x25 (v26 + 23776)
  let t26 := advanceData t25 (sitePC base 26) .x5 word
  let t27 := advanceData t26 (sitePC base 27) .x25 ((v26 + 23776) + word)
  have k23 : Kept s t23 := advance_kept (.refl s) _ _ _ rfl
  have k24 : Kept s t24 := advance_kept k23 _ _ _ rfl
  have k25 : Kept s t25 := advance_kept k24 _ _ _ rfl
  have k26 : Kept s t26 := advance_kept k25 _ _ _ rfl
  have k27 : Kept s t27 := advance_kept k26 _ _ _ rfl
  have r22 : BodyReplay base stop s [mark base 22] t23 := by
    have run := upper_register (region _ (.refl s) rfl) 22 pc
      6 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have r23 : BodyReplay base stop t23 [mark base 23] t24 := by
    have h17 : t23.regs.get? .x17 = some 24576 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k23 rfl) 23 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-800) 24576 rfl h17
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have r24 : BodyReplay base stop t24 [mark base 24] t25 := by
    have h26 : t24.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t24.regs.get? .x17 = some 23776 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k24 rfl) 24 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 25) v26 23776 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  have r25 : BodyReplay base stop t25 [observe (sitePC base 25) (siteAt 25) ((v26 + 23776) + 8#64)] t26 := by
    have h25 : t25.regs.get? .x25 = some (v26 + 23776) :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t25 (siteAt 25) = ((v26 + 23776) + 8#64) := by
      change (t25.regs.get? .x25).getD 0 + 8#64 = _
      rw [h25]
      rfl
    have input := grant _ (kept_put k25 .nextPC (fallPC base 25) rfl) rfl
    have path := load_dword (region _ k25 rfl) 25 (read_put _ _ _) (.Regidx 25) (.Regidx 5) 8 (v26 + 23776) rfl h25 input
    have loaded : mappedBytes (view p t25) ((v26 + 23776) + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 25 26 _ rfl] at path
    exact path
  have r26 : BodyReplay base stop t26 [mark base 26] t27 := by
    have h25 : t26.regs.get? .x25 = some (v26 + 23776) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have h5 : t26.regs.get? .x5 = some word :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k26 rfl) 26 (read_put _ _ _)
      (.Regidx 5) (.Regidx 25) (.Regidx 25) (v26 + 23776) word rfl h25 h5
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  exact ⟨r22.append (r23.append (r24.append (r25.append (r26)))),k27⟩

def listBoundsTrace (base v9 : Address) := [mark base 27,
  mark base 28,
  observe (sitePC base 29) (siteAt 29) (v9 + 24#64),
  mark base 30,
  mark base 31,
  mark base 32]

def listBoundsState (base v9 v25 word : Address) (s : Machine) :=
  let t28 := advanceData s (sitePC base 28) .x18 (v9 - v25)
  let t29 := advanceData t28 (sitePC base 29) .x18 ((v9 - v25) >>> 5)
  let t30 := advanceData t29 (sitePC base 30) .x19 word
  let t31 := advanceData t30 (sitePC base 31) .x19 (word + ((v9 - v25) >>> 5))
  let t32 := advanceData t31 (sitePC base 32) .x18 (((v9 - v25) >>> 5) + 1)
  let t33 := advanceData t32 (sitePC base 33) .x20 0
  t33

theorem listBounds_run {p : Placement} {s : Machine} {base stop v9 v25 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg25 : s.regs.get? .x25 = some v25)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v9 + 24#64))
    (data : mappedBytes (view p s) (v9 + 24#64) 8 = word) :
    BodyReplay base stop s (listBoundsTrace base v9) (listBoundsState base v9 v25 word s) ∧
      Kept s (listBoundsState base v9 v25 word s) := by
  let t28 := advanceData s (sitePC base 28) .x18 (v9 - v25)
  let t29 := advanceData t28 (sitePC base 29) .x18 ((v9 - v25) >>> 5)
  let t30 := advanceData t29 (sitePC base 30) .x19 word
  let t31 := advanceData t30 (sitePC base 31) .x19 (word + ((v9 - v25) >>> 5))
  let t32 := advanceData t31 (sitePC base 32) .x18 (((v9 - v25) >>> 5) + 1)
  let t33 := advanceData t32 (sitePC base 33) .x20 0
  have k28 : Kept s t28 := advance_kept (.refl s) _ _ _ rfl
  have k29 : Kept s t29 := advance_kept k28 _ _ _ rfl
  have k30 : Kept s t30 := advance_kept k29 _ _ _ rfl
  have k31 : Kept s t31 := advance_kept k30 _ _ _ rfl
  have k32 : Kept s t32 := advance_kept k31 _ _ _ rfl
  have k33 : Kept s t33 := advance_kept k32 _ _ _ rfl
  have r27 : BodyReplay base stop s [mark base 27] t28 := by
    have run := subtract_registers (region _ (.refl s) rfl) 27 pc
      (.Regidx 25) (.Regidx 9) (.Regidx 18) v9 v25 rfl arg9 arg25
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have r28 : BodyReplay base stop t28 [mark base 28] t29 := by
    have h18 : t28.regs.get? .x18 = some (v9 - v25) :=
      (advance_here _ _ _ _ (by decide))
    have run := shift_right_five (region _ k28 rfl) 28 (read_put _ _ _)
      (.Regidx 18) (.Regidx 18) (v9 - v25) rfl h18
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have r29 : BodyReplay base stop t29 [observe (sitePC base 29) (siteAt 29) (v9 + 24#64)] t30 := by
    have h9 : t29.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9))
    have addr : effectiveAddress t29 (siteAt 29) = (v9 + 24#64) := by
      change (t29.regs.get? .x9).getD 0 + 24#64 = _
      rw [h9]
      rfl
    have input := grant _ (kept_put k29 .nextPC (fallPC base 29) rfl) rfl
    have path := load_dword (region _ k29 rfl) 29 (read_put _ _ _) (.Regidx 9) (.Regidx 19) 24 v9 rfl h9 input
    have loaded : mappedBytes (view p t29) (v9 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 29 30 _ rfl] at path
    exact path
  have r30 : BodyReplay base stop t30 [mark base 30] t31 := by
    have h19 : t30.regs.get? .x19 = some word :=
      (advance_here _ _ _ _ (by decide))
    have h18 : t30.regs.get? .x18 = some ((v9 - v25) >>> 5) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := add_registers (region _ k30 rfl) 30 (read_put _ _ _)
      (.Regidx 18) (.Regidx 19) (.Regidx 19) word ((v9 - v25) >>> 5) rfl h19 h18
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have r31 : BodyReplay base stop t31 [mark base 31] t32 := by
    have h18 : t31.regs.get? .x18 = some ((v9 - v25) >>> 5) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide))))
    have run := add_register_immediate (region _ k31 rfl) 31 (read_put _ _ _)
      (.Regidx 18) (.Regidx 18) (1) ((v9 - v25) >>> 5) rfl h18
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  have r32 : BodyReplay base stop t32 [mark base 32] t33 := by
    have run := add_register_immediate (region _ k32 rfl) 32 (read_put _ _ _)
      (.Regidx 0) (.Regidx 20) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
    exact run
  exact ⟨r27.append (r28.append (r29.append (r30.append (r31.append (r32))))),k33⟩

def itemAddressTrace (base v18 v25 : Address) := [mark base 34,
  mark base 35,
  observe (sitePC base 36) (siteAt 36) (((v18 <<< 5) + v25) + 24#64),
  mark base 37]

def itemAddressState (base v18 v25 word : Address) (s : Machine) :=
  let t35 := advanceData s (sitePC base 35) .x11 (v18 <<< 5)
  let t36 := advanceData t35 (sitePC base 36) .x11 ((v18 <<< 5) + v25)
  let t37 := advanceData t36 (sitePC base 37) .x5 word
  let t38 := advanceData t37 (sitePC base 38) .x18 (v18 + word)
  t38

theorem itemAddress_run {p : Placement} {s : Machine} {base stop v18 v25 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg25 : s.regs.get? .x25 = some v25)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (((v18 <<< 5) + v25) + 24#64))
    (data : mappedBytes (view p s) (((v18 <<< 5) + v25) + 24#64) 8 = word) :
    BodyReplay base stop s (itemAddressTrace base v18 v25) (itemAddressState base v18 v25 word s) ∧
      Kept s (itemAddressState base v18 v25 word s) := by
  let t35 := advanceData s (sitePC base 35) .x11 (v18 <<< 5)
  let t36 := advanceData t35 (sitePC base 36) .x11 ((v18 <<< 5) + v25)
  let t37 := advanceData t36 (sitePC base 37) .x5 word
  let t38 := advanceData t37 (sitePC base 38) .x18 (v18 + word)
  have k35 : Kept s t35 := advance_kept (.refl s) _ _ _ rfl
  have k36 : Kept s t36 := advance_kept k35 _ _ _ rfl
  have k37 : Kept s t37 := advance_kept k36 _ _ _ rfl
  have k38 : Kept s t38 := advance_kept k37 _ _ _ rfl
  have r34 : BodyReplay base stop s [mark base 34] t35 := by
    have run := shift_left_5 (region _ (.refl s) rfl) 34 pc
      (.Regidx 18) (.Regidx 11) v18 rfl arg18
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have r35 : BodyReplay base stop t35 [mark base 35] t36 := by
    have h11 : t35.regs.get? .x11 = some (v18 <<< 5) :=
      (advance_here _ _ _ _ (by decide))
    have h25 : t35.regs.get? .x25 = some v25 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg25)
    have run := add_registers (region _ k35 rfl) 35 (read_put _ _ _)
      (.Regidx 25) (.Regidx 11) (.Regidx 11) (v18 <<< 5) v25 rfl h11 h25
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have r36 : BodyReplay base stop t36 [observe (sitePC base 36) (siteAt 36) (((v18 <<< 5) + v25) + 24#64)] t37 := by
    have h11 : t36.regs.get? .x11 = some ((v18 <<< 5) + v25) :=
      (advance_here _ _ _ _ (by decide))
    have addr : effectiveAddress t36 (siteAt 36) = (((v18 <<< 5) + v25) + 24#64) := by
      change (t36.regs.get? .x11).getD 0 + 24#64 = _
      rw [h11]
      rfl
    have input := grant _ (kept_put k36 .nextPC (fallPC base 36) rfl) rfl
    have path := load_dword (region _ k36 rfl) 36 (read_put _ _ _) (.Regidx 11) (.Regidx 5) 24 ((v18 <<< 5) + v25) rfl h11 input
    have loaded : mappedBytes (view p t36) (((v18 <<< 5) + v25) + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 36 37 _ rfl] at path
    exact path
  have r37 : BodyReplay base stop t37 [mark base 37] t38 := by
    have h18 : t37.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18)))
    have h5 : t37.regs.get? .x5 = some word :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k37 rfl) 37 (read_put _ _ _)
      (.Regidx 5) (.Regidx 18) (.Regidx 18) v18 word rfl h18 h5
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  exact ⟨r34.append (r35.append (r36.append (r37))),k38⟩

def takeValueTrace (base : Address) := [mark base 41]

def takeValueState (base v10 : Address) (s : Machine) :=
  let t42 := advanceData s (sitePC base 42) .x22 v10
  t42

theorem takeValue_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (takeValueTrace base) (takeValueState base v10 s) ∧
      Kept s (takeValueState base v10 s) := by
  let t42 := advanceData s (sitePC base 42) .x22 v10
  have k42 : Kept s t42 := advance_kept (.refl s) _ _ _ rfl
  have r41 : BodyReplay base stop s [mark base 41] t42 := by
    have run := move_register (region _ (.refl s) rfl) 41 pc
      (.Regidx 10) (.Regidx 22) v10 rfl arg10
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  exact ⟨r41,k42⟩

end Discv5.OnFindNode.RISCV64
