import Proofs.Discv5OnMessagePacketRISCV64Gates

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

def sessionArgsTrace (base : Address) := [mark base 14, mark base 15, mark base 16, mark base 17, mark base 18]

def sessionArgsState (base v10 : Address) (s : Machine) :=
  let t15 := advanceData s (sitePC base 15) .x26 v10
  let t16 := advanceData t15 (sitePC base 16) .x9 (v10 + (176))
  let t17 := advanceData t16 (sitePC base 17) .x18 (v10 + (32))
  let t18 := advanceData t17 (sitePC base 18) .x11 (v10 + (176))
  let t19 := advanceData t18 (sitePC base 19) .x12 (v10 + (32))
  t19

theorem sessionArgs_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (sessionArgsTrace base) (sessionArgsState base v10 s) ∧ Kept s (sessionArgsState base v10 s) := by
  let t15 := advanceData s (sitePC base 15) .x26 v10
  let t16 := advanceData t15 (sitePC base 16) .x9 (v10 + (176))
  let t17 := advanceData t16 (sitePC base 17) .x18 (v10 + (32))
  let t18 := advanceData t17 (sitePC base 18) .x11 (v10 + (176))
  let t19 := advanceData t18 (sitePC base 19) .x12 (v10 + (32))
  have k15 : Kept s t15 := advance_kept (.refl s) _ _ _ rfl
  have k16 : Kept s t16 := advance_kept k15 _ _ _ rfl
  have k17 : Kept s t17 := advance_kept k16 _ _ _ rfl
  have k18 : Kept s t18 := advance_kept k17 _ _ _ rfl
  have k19 : Kept s t19 := advance_kept k18 _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] t15 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have r15 : BodyReplay base stop t15 [mark base 15] t16 := by
    have h26 : t15.regs.get? .x26 = some v10 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k15 rfl) 15 (read_put _ _ _)
      (.Regidx 26) (.Regidx 9) (176) v10 rfl h26
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have r16 : BodyReplay base stop t16 [mark base 16] t17 := by
    have h26 : t16.regs.get? .x26 = some v10 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := add_register_immediate (region _ k16 rfl) 16 (read_put _ _ _)
      (.Regidx 26) (.Regidx 18) (32) v10 rfl h26
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop t17 [mark base 17] t18 := by
    have h9 : t17.regs.get? .x9 = some (v10 + (176)) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := move_register (region _ k17 rfl) 17 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) (v10 + (176)) rfl h9
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have r18 : BodyReplay base stop t18 [mark base 18] t19 := by
    have h18 : t18.regs.get? .x18 = some (v10 + (32)) :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := move_register (region _ k18 rfl) 18 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) (v10 + (32)) rfl h18
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  exact ⟨r14.append (r15.append (r16.append (r17.append (r18)))),k19⟩

def decryptArgsTrace (base : Address) := [mark base 21, mark base 22, mark base 23, mark base 24, mark base 25, mark base 26, mark base 27, mark base 28, mark base 29]

def decryptArgsState (base v10 v26 : Address) (s : Machine) :=
  let t22 := advanceData s (sitePC base 22) .x19 v10
  let t23 := advanceData t22 (sitePC base 23) .x10 (v26 + (136))
  let t24 := advanceData t23 (sitePC base 24) .x11 (v10 + (88))
  let t25 := advanceData t24 (sitePC base 25) .x17 8192
  let t26 := advanceData t25 (sitePC base 26) .x17 8080
  let t27 := advanceData t26 (sitePC base 27) .x12 (v26 + 8080)
  let t28 := advanceData t27 (sitePC base 28) .x17 4096
  let t29 := advanceData t28 (sitePC base 29) .x17 5472
  let t30 := advanceData t29 (sitePC base 30) .x13 (v26 + 5472)
  t30

theorem decryptArgs_run {p : Placement} {s : Machine} {base stop v10 v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg10 : s.regs.get? .x10 = some v10)
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (decryptArgsTrace base) (decryptArgsState base v10 v26 s) ∧ Kept s (decryptArgsState base v10 v26 s) := by
  let t22 := advanceData s (sitePC base 22) .x19 v10
  let t23 := advanceData t22 (sitePC base 23) .x10 (v26 + (136))
  let t24 := advanceData t23 (sitePC base 24) .x11 (v10 + (88))
  let t25 := advanceData t24 (sitePC base 25) .x17 8192
  let t26 := advanceData t25 (sitePC base 26) .x17 8080
  let t27 := advanceData t26 (sitePC base 27) .x12 (v26 + 8080)
  let t28 := advanceData t27 (sitePC base 28) .x17 4096
  let t29 := advanceData t28 (sitePC base 29) .x17 5472
  let t30 := advanceData t29 (sitePC base 30) .x13 (v26 + 5472)
  have k22 : Kept s t22 := advance_kept (.refl s) _ _ _ rfl
  have k23 : Kept s t23 := advance_kept k22 _ _ _ rfl
  have k24 : Kept s t24 := advance_kept k23 _ _ _ rfl
  have k25 : Kept s t25 := advance_kept k24 _ _ _ rfl
  have k26 : Kept s t26 := advance_kept k25 _ _ _ rfl
  have k27 : Kept s t27 := advance_kept k26 _ _ _ rfl
  have k28 : Kept s t28 := advance_kept k27 _ _ _ rfl
  have k29 : Kept s t29 := advance_kept k28 _ _ _ rfl
  have k30 : Kept s t30 := advance_kept k29 _ _ _ rfl
  have r21 : BodyReplay base stop s [mark base 21] t22 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 21 pc
      (.Regidx 10) (.Regidx 19) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have r22 : BodyReplay base stop t22 [mark base 22] t23 := by
    have h26 : t22.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)
    have run := add_register_immediate (region _ k22 rfl) 22 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) (136) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have r23 : BodyReplay base stop t23 [mark base 23] t24 := by
    have h19 : t23.regs.get? .x19 = some v10 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := add_register_immediate (region _ k23 rfl) 23 (read_put _ _ _)
      (.Regidx 19) (.Regidx 11) (88) v10 rfl h19
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have r24 : BodyReplay base stop t24 [mark base 24] t25 := by
    have run := upper_register (region _ k24 rfl) 24 (read_put _ _ _)
      2 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  have r25 : BodyReplay base stop t25 [mark base 25] t26 := by
    have h17 : t25.regs.get? .x17 = some 8192 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k25 rfl) 25 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-112) 8192 rfl h17
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have r26 : BodyReplay base stop t26 [mark base 26] t27 := by
    have h26 : t26.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))))
    have h17 : t26.regs.get? .x17 = some 8080 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k26 rfl) 26 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 12) v26 8080 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have r27 : BodyReplay base stop t27 [mark base 27] t28 := by
    have run := upper_register (region _ k27 rfl) 27 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have r28 : BodyReplay base stop t28 [mark base 28] t29 := by
    have h17 : t28.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k28 rfl) 28 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1376) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have r29 : BodyReplay base stop t29 [mark base 29] t30 := by
    have h26 : t29.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))))))
    have h17 : t29.regs.get? .x17 = some 5472 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k29 rfl) 29 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 13) v26 5472 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  exact ⟨r21.append (r22.append (r23.append (r24.append (r25.append (r26.append (r27.append (r28.append (r29)))))))),k30⟩

def loadNowTrace (base v26 : Address) := [observe (sitePC base 32) (siteAt 32) (v26 + 24#64)]

def loadNowState (base word : Address) (s : Machine) :=
  let t33 := advanceData s (sitePC base 33) .x5 word
  t33

theorem loadNow_run {p : Placement} {s : Machine} {base stop v26 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v26 + 24#64))
    (data : mappedBytes (view p s) (v26 + 24#64) 8 = word) :
    BodyReplay base stop s (loadNowTrace base v26) (loadNowState base word s) ∧
      Kept s (loadNowState base word s) := by
  let t33 := advanceData s (sitePC base 33) .x5 word
  have k33 : Kept s t33 := advance_kept (.refl s) _ _ _ rfl
  have r32 : BodyReplay base stop s [observe (sitePC base 32) (siteAt 32) (v26 + 24#64)] t33 := by
    have addr : effectiveAddress s (siteAt 32) = (v26 + 24#64) := by
      change (s.regs.get? .x26).getD 0 + 24#64 = _
      rw [arg26]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 32) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 32 pc (.Regidx 26) (.Regidx 5) 24 v26 rfl arg26 input
    have loaded : mappedBytes (view p s) (v26 + (24 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 32 33 _ rfl] at path
    exact path
  exact ⟨r32,k33⟩

def tickTrace (base : Address) := [mark base 33]

def tickState (base v5 : Address) (s : Machine) :=
  let t34 := advanceData s (sitePC base 34) .x5 (v5 + (1))
  t34

theorem tick_run {p : Placement} {s : Machine} {base stop v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg5 : s.regs.get? .x5 = some v5) :
    BodyReplay base stop s (tickTrace base) (tickState base v5 s) ∧ Kept s (tickState base v5 s) := by
  let t34 := advanceData s (sitePC base 34) .x5 (v5 + (1))
  have k34 : Kept s t34 := advance_kept (.refl s) _ _ _ rfl
  have r33 : BodyReplay base stop s [mark base 33] t34 := by
    have h5 : s.regs.get? .x5 = some v5 :=
      arg5
    have run := add_register_immediate (region _ (.refl s) rfl) 33 pc
      (.Regidx 5) (.Regidx 5) (1) v5 rfl h5
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  exact ⟨r33,k34⟩

def refreshTrace (base v19 : Address) := [observe (sitePC base 34) (siteAt 34) (v19 + 64#64)]

def refreshState (p : Placement) (base v19 v5 : Address) (s : Machine) :=
  let t35 := storedWord p base 34 s (v19 + 64#64) v5
  t35

theorem refresh_run {p : Placement} {s : Machine} {base stop v19 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 34)) (v19 + 64#64) (p.physical (v19 + 64#64)))
    (aligned : (v19 + 64#64).toNat % 8 = 0) :
    BodyReplay base stop s (refreshTrace base v19) (refreshState p base v19 v5 s) := by
  let t35 := storedWord p base 34 s (v19 + 64#64) v5
  have r34 : BodyReplay base stop s [observe (sitePC base 34) (siteAt 34) (v19 + 64#64)] t35 := by
    have addr : effectiveAddress s (siteAt 34) = (v19 + 64#64) := by
      change (s.regs.get? .x19).getD 0 + 64#64 = _
      rw [arg19]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 34 pc (.Regidx 5) (.Regidx 19) 64 v19 v5 rfl arg19 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r34

def dispatchArgsTrace (base : Address) := [mark base 35]

def dispatchArgsState (base v26 : Address) (s : Machine) :=
  let t36 := advanceData s (sitePC base 36) .x10 v26
  t36

theorem dispatchArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (dispatchArgsTrace base) (dispatchArgsState base v26 s) ∧ Kept s (dispatchArgsState base v26 s) := by
  let t36 := advanceData s (sitePC base 36) .x10 v26
  have k36 : Kept s t36 := advance_kept (.refl s) _ _ _ rfl
  have r35 : BodyReplay base stop s [mark base 35] t36 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 35 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  exact ⟨r35,k36⟩

def probeArgsTrace (base : Address) := [mark base 38, mark base 39, mark base 40, mark base 41]

def probeArgsState (base v26 v9 v18 : Address) (s : Machine) :=
  let t39 := advanceData s (sitePC base 39) .x10 v26
  let t40 := advanceData t39 (sitePC base 40) .x11 v9
  let t41 := advanceData t40 (sitePC base 41) .x12 v18
  let t42 := advanceData t41 (sitePC base 42) .x13 0
  t42

theorem probeArgs_run {p : Placement} {s : Machine} {base stop v26 v9 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg9 : s.regs.get? .x9 = some v9)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (probeArgsTrace base) (probeArgsState base v26 v9 v18 s) ∧ Kept s (probeArgsState base v26 v9 v18 s) := by
  let t39 := advanceData s (sitePC base 39) .x10 v26
  let t40 := advanceData t39 (sitePC base 40) .x11 v9
  let t41 := advanceData t40 (sitePC base 41) .x12 v18
  let t42 := advanceData t41 (sitePC base 42) .x13 0
  have k39 : Kept s t39 := advance_kept (.refl s) _ _ _ rfl
  have k40 : Kept s t40 := advance_kept k39 _ _ _ rfl
  have k41 : Kept s t41 := advance_kept k40 _ _ _ rfl
  have k42 : Kept s t42 := advance_kept k41 _ _ _ rfl
  have r38 : BodyReplay base stop s [mark base 38] t39 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 38 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have r39 : BodyReplay base stop t39 [mark base 39] t40 := by
    have h9 : t39.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9)
    have run := move_register (region _ k39 rfl) 39 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h9
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have r40 : BodyReplay base stop t40 [mark base 40] t41 := by
    have h18 : t40.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18))
    have run := move_register (region _ k40 rfl) 40 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    have run := add_register_immediate (region _ k41 rfl) 41 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  exact ⟨r38.append (r39.append (r40.append (r41))),k42⟩

def keepSlotTrace (base : Address) := [mark base 43]

def keepSlotState (base v10 : Address) (s : Machine) :=
  let t44 := advanceData s (sitePC base 44) .x19 v10
  t44

theorem keepSlot_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (keepSlotTrace base) (keepSlotState base v10 s) ∧ Kept s (keepSlotState base v10 s) := by
  let t44 := advanceData s (sitePC base 44) .x19 v10
  have k44 : Kept s t44 := advance_kept (.refl s) _ _ _ rfl
  have r43 : BodyReplay base stop s [mark base 43] t44 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 43 pc
      (.Regidx 10) (.Regidx 19) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  exact ⟨r43,k44⟩

def allocateArgsTrace (base : Address) := [mark base 45, mark base 46, mark base 47, mark base 48]

def allocateArgsState (base v26 v9 v18 : Address) (s : Machine) :=
  let t46 := advanceData s (sitePC base 46) .x10 v26
  let t47 := advanceData t46 (sitePC base 47) .x11 v9
  let t48 := advanceData t47 (sitePC base 48) .x12 v18
  let t49 := advanceData t48 (sitePC base 49) .x13 1
  t49

theorem allocateArgs_run {p : Placement} {s : Machine} {base stop v26 v9 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg9 : s.regs.get? .x9 = some v9)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (allocateArgsTrace base) (allocateArgsState base v26 v9 v18 s) ∧ Kept s (allocateArgsState base v26 v9 v18 s) := by
  let t46 := advanceData s (sitePC base 46) .x10 v26
  let t47 := advanceData t46 (sitePC base 47) .x11 v9
  let t48 := advanceData t47 (sitePC base 48) .x12 v18
  let t49 := advanceData t48 (sitePC base 49) .x13 1
  have k46 : Kept s t46 := advance_kept (.refl s) _ _ _ rfl
  have k47 : Kept s t47 := advance_kept k46 _ _ _ rfl
  have k48 : Kept s t48 := advance_kept k47 _ _ _ rfl
  have k49 : Kept s t49 := advance_kept k48 _ _ _ rfl
  have r45 : BodyReplay base stop s [mark base 45] t46 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 45 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have r46 : BodyReplay base stop t46 [mark base 46] t47 := by
    have h9 : t46.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9)
    have run := move_register (region _ k46 rfl) 46 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h9
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] t48 := by
    have h18 : t47.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18))
    have run := move_register (region _ k47 rfl) 47 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop t48 [mark base 48] t49 := by
    have run := add_register_immediate (region _ k48 rfl) 48 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) (1) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  exact ⟨r45.append (r46.append (r47.append (r48))),k49⟩

def createArgsTrace (base : Address) := [mark base 50, mark base 51, mark base 52]

def createArgsState (base v10 v26 : Address) (s : Machine) :=
  let t51 := advanceData s (sitePC base 51) .x19 v10
  let t52 := advanceData t51 (sitePC base 52) .x10 v26
  let t53 := advanceData t52 (sitePC base 53) .x11 v10
  t53

theorem createArgs_run {p : Placement} {s : Machine} {base stop v10 v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (arg10 : s.regs.get? .x10 = some v10)
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (createArgsTrace base) (createArgsState base v10 v26 s) ∧ Kept s (createArgsState base v10 v26 s) := by
  let t51 := advanceData s (sitePC base 51) .x19 v10
  let t52 := advanceData t51 (sitePC base 52) .x10 v26
  let t53 := advanceData t52 (sitePC base 53) .x11 v10
  have k51 : Kept s t51 := advance_kept (.refl s) _ _ _ rfl
  have k52 : Kept s t52 := advance_kept k51 _ _ _ rfl
  have k53 : Kept s t53 := advance_kept k52 _ _ _ rfl
  have r50 : BodyReplay base stop s [mark base 50] t51 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 50 pc
      (.Regidx 10) (.Regidx 19) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  have r51 : BodyReplay base stop t51 [mark base 51] t52 := by
    have h26 : t51.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)
    have run := move_register (region _ k51 rfl) 51 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have r52 : BodyReplay base stop t52 [mark base 52] t53 := by
    have h19 : t52.regs.get? .x19 = some v10 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide)))
    have run := move_register (region _ k52 rfl) 52 (read_put _ _ _)
      (.Regidx 19) (.Regidx 11) v10 rfl h19
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  exact ⟨r50.append (r51.append (r52)),k53⟩

def sendArgsTrace (base : Address) := [mark base 54, mark base 55]

def sendArgsState (base v26 v19 : Address) (s : Machine) :=
  let t55 := advanceData s (sitePC base 55) .x10 v26
  let t56 := advanceData t55 (sitePC base 56) .x11 v19
  t56

theorem sendArgs_run {p : Placement} {s : Machine} {base stop v26 v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (sendArgsTrace base) (sendArgsState base v26 v19 s) ∧ Kept s (sendArgsState base v26 v19 s) := by
  let t55 := advanceData s (sitePC base 55) .x10 v26
  let t56 := advanceData t55 (sitePC base 56) .x11 v19
  have k55 : Kept s t55 := advance_kept (.refl s) _ _ _ rfl
  have k56 : Kept s t56 := advance_kept k55 _ _ _ rfl
  have r54 : BodyReplay base stop s [mark base 54] t55 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 54 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  have r55 : BodyReplay base stop t55 [mark base 55] t56 := by
    have h19 : t55.regs.get? .x19 = some v19 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg19)
    have run := move_register (region _ k55 rfl) 55 (read_put _ _ _)
      (.Regidx 19) (.Regidx 11) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  exact ⟨r54.append (r55),k56⟩

end Discv5.OnMessagePacket.RISCV64
