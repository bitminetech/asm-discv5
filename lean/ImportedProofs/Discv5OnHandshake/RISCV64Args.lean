import ImportedProofs.Discv5OnHandshake.RISCV64Cells

namespace Discv5.OnHandshake.RISCV64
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

def workTrace (base : Address) := [mark base 14]

def workState (base v10 : Address) (s : Machine) :=
  let t15 := advanceData s (sitePC base 15) .x26 v10
  t15

theorem work_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (workTrace base) (workState base v10 s) ∧
      Kept s (workState base v10 s) := by
  let t15 := advanceData s (sitePC base 15) .x26 v10
  have k15 : Kept s t15 := advance_kept (.refl s) _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] t15 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  exact ⟨r14,k15⟩

def probeArgsTrace (base : Address) := [mark base 16, mark base 17, mark base 18, mark base 19]

def probeArgsState (base v26 : Address) (s : Machine) :=
  let t17 := advanceData s (sitePC base 17) .x20 (v26 + 176)
  let t18 := advanceData t17 (sitePC base 18) .x11 (v26 + 176)
  let t19 := advanceData t18 (sitePC base 19) .x12 (v26 + 32)
  let t20 := advanceData t19 (sitePC base 20) .x13 0
  t20

theorem probeArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (probeArgsTrace base) (probeArgsState base v26 s) ∧
      Kept s (probeArgsState base v26 s) := by
  let t17 := advanceData s (sitePC base 17) .x20 (v26 + 176)
  let t18 := advanceData t17 (sitePC base 18) .x11 (v26 + 176)
  let t19 := advanceData t18 (sitePC base 19) .x12 (v26 + 32)
  let t20 := advanceData t19 (sitePC base 20) .x13 0
  have k17 : Kept s t17 := advance_kept (.refl s) _ _ _ rfl
  have k18 : Kept s t18 := advance_kept k17 _ _ _ rfl
  have k19 : Kept s t19 := advance_kept k18 _ _ _ rfl
  have k20 : Kept s t20 := advance_kept k19 _ _ _ rfl
  have r16 : BodyReplay base stop s [mark base 16] t17 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := add_register_immediate (region _ (.refl s) rfl) 16 pc
      (.Regidx 26) (.Regidx 20) (176) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop t17 [mark base 17] t18 := by
    have h20 : t17.regs.get? .x20 = some (v26 + 176) :=
      (advance_here _ _ _ _ (by decide))
    have run := move_register (region _ k17 rfl) 17 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) (v26 + 176) rfl h20
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have r18 : BodyReplay base stop t18 [mark base 18] t19 := by
    have h26 : t18.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have run := add_register_immediate (region _ k18 rfl) 18 (read_put _ _ _)
      (.Regidx 26) (.Regidx 12) (32) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have r19 : BodyReplay base stop t19 [mark base 19] t20 := by
    have run := add_register_immediate (region _ k19 rfl) 19 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  exact ⟨r16.append (r17.append (r18.append (r19))),k20⟩

def keepSlotTrace (base : Address) := [mark base 22, mark base 23]

def keepSlotState (base v10 : Address) (s : Machine) :=
  let t23 := advanceData s (sitePC base 23) .x9 v10
  let t24 := advanceData t23 (sitePC base 24) .x21 0
  t24

theorem keepSlot_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (keepSlotTrace base) (keepSlotState base v10 s) ∧
      Kept s (keepSlotState base v10 s) := by
  let t23 := advanceData s (sitePC base 23) .x9 v10
  let t24 := advanceData t23 (sitePC base 24) .x21 0
  have k23 : Kept s t23 := advance_kept (.refl s) _ _ _ rfl
  have k24 : Kept s t24 := advance_kept k23 _ _ _ rfl
  have r22 : BodyReplay base stop s [mark base 22] t23 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 22 pc
      (.Regidx 10) (.Regidx 9) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have r23 : BodyReplay base stop t23 [mark base 23] t24 := by
    have run := add_register_immediate (region _ k23 rfl) 23 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  exact ⟨r22.append (r23),k24⟩

def reserveTrace (base : Address) := [mark base 26, mark base 27, mark base 28, mark base 29]

def reserveState (base v26 : Address) (s : Machine) :=
  let t27 := advanceData s (sitePC base 27) .x17 12288
  let t28 := advanceData t27 (sitePC base 28) .x17 13536
  let t29 := advanceData t28 (sitePC base 29) .x11 (v26 + 13536)
  let t30 := advanceData t29 (sitePC base 30) .x5 5
  t30

theorem reserve_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 26))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (reserveTrace base) (reserveState base v26 s) ∧
      Kept s (reserveState base v26 s) := by
  let t27 := advanceData s (sitePC base 27) .x17 12288
  let t28 := advanceData t27 (sitePC base 28) .x17 13536
  let t29 := advanceData t28 (sitePC base 29) .x11 (v26 + 13536)
  let t30 := advanceData t29 (sitePC base 30) .x5 5
  have k27 : Kept s t27 := advance_kept (.refl s) _ _ _ rfl
  have k28 : Kept s t28 := advance_kept k27 _ _ _ rfl
  have k29 : Kept s t29 := advance_kept k28 _ _ _ rfl
  have k30 : Kept s t30 := advance_kept k29 _ _ _ rfl
  have r26 : BodyReplay base stop s [mark base 26] t27 := by
    have run := upper_register (region _ (.refl s) rfl) 26 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have r27 : BodyReplay base stop t27 [mark base 27] t28 := by
    have h17 : t27.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k27 rfl) 27 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1248) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have r28 : BodyReplay base stop t28 [mark base 28] t29 := by
    have h26 : t28.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t28.regs.get? .x17 = some 13536 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k28 rfl) 28 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) v26 13536 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have r29 : BodyReplay base stop t29 [mark base 29] t30 := by
    have run := add_register_immediate (region _ k29 rfl) 29 (read_put _ _ _)
      (.Regidx 0) (.Regidx 5) 5 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  exact ⟨r26.append (r27.append (r28.append (r29))),k30⟩

def decodeArgsTrace (base : Address) := [mark base 32, mark base 33, mark base 34, mark base 35]

def decodeArgsState (base v26 : Address) (s : Machine) :=
  let t33 := advanceData s (sitePC base 33) .x10 (v26 + 336)
  let t34 := advanceData t33 (sitePC base 34) .x17 4096
  let t35 := advanceData t34 (sitePC base 35) .x17 2264
  let t36 := advanceData t35 (sitePC base 36) .x12 (v26 + 2264)
  t36

theorem decodeArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (decodeArgsTrace base) (decodeArgsState base v26 s) ∧
      Kept s (decodeArgsState base v26 s) := by
  let t33 := advanceData s (sitePC base 33) .x10 (v26 + 336)
  let t34 := advanceData t33 (sitePC base 34) .x17 4096
  let t35 := advanceData t34 (sitePC base 35) .x17 2264
  let t36 := advanceData t35 (sitePC base 36) .x12 (v26 + 2264)
  have k33 : Kept s t33 := advance_kept (.refl s) _ _ _ rfl
  have k34 : Kept s t34 := advance_kept k33 _ _ _ rfl
  have k35 : Kept s t35 := advance_kept k34 _ _ _ rfl
  have k36 : Kept s t36 := advance_kept k35 _ _ _ rfl
  have r32 : BodyReplay base stop s [mark base 32] t33 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := add_register_immediate (region _ (.refl s) rfl) 32 pc
      (.Regidx 26) (.Regidx 10) (336) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
    exact run
  have r33 : BodyReplay base stop t33 [mark base 33] t34 := by
    have run := upper_register (region _ k33 rfl) 33 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  have r34 : BodyReplay base stop t34 [mark base 34] t35 := by
    have h17 : t34.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k34 rfl) 34 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have r35 : BodyReplay base stop t35 [mark base 35] t36 := by
    have h26 : t35.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))
    have h17 : t35.regs.get? .x17 = some 2264 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k35 rfl) 35 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 12) v26 2264 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  exact ⟨r32.append (r33.append (r34.append (r35))),k36⟩

def equalArgsTrace (base : Address) := [mark base 38, mark base 39, mark base 40, mark base 41, mark base 42]

def equalArgsState (base v26 v20 : Address) (s : Machine) :=
  let t39 := advanceData s (sitePC base 39) .x17 4096
  let t40 := advanceData t39 (sitePC base 40) .x17 2264
  let t41 := advanceData t40 (sitePC base 41) .x10 (v26 + 2264)
  let t42 := advanceData t41 (sitePC base 42) .x11 v20
  let t43 := advanceData t42 (sitePC base 43) .x12 32
  t43

theorem equalArgs_run {p : Placement} {s : Machine} {base stop v26 v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (equalArgsTrace base) (equalArgsState base v26 v20 s) ∧
      Kept s (equalArgsState base v26 v20 s) := by
  let t39 := advanceData s (sitePC base 39) .x17 4096
  let t40 := advanceData t39 (sitePC base 40) .x17 2264
  let t41 := advanceData t40 (sitePC base 41) .x10 (v26 + 2264)
  let t42 := advanceData t41 (sitePC base 42) .x11 v20
  let t43 := advanceData t42 (sitePC base 43) .x12 32
  have k39 : Kept s t39 := advance_kept (.refl s) _ _ _ rfl
  have k40 : Kept s t40 := advance_kept k39 _ _ _ rfl
  have k41 : Kept s t41 := advance_kept k40 _ _ _ rfl
  have k42 : Kept s t42 := advance_kept k41 _ _ _ rfl
  have k43 : Kept s t43 := advance_kept k42 _ _ _ rfl
  have r38 : BodyReplay base stop s [mark base 38] t39 := by
    have run := upper_register (region _ (.refl s) rfl) 38 pc
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have r39 : BodyReplay base stop t39 [mark base 39] t40 := by
    have h17 : t39.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k39 rfl) 39 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have r40 : BodyReplay base stop t40 [mark base 40] t41 := by
    have h26 : t40.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t40.regs.get? .x17 = some 2264 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k40 rfl) 40 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 10) v26 2264 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    have h20 : t41.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20)))
    have run := move_register (region _ k41 rfl) 41 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h20
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have r42 : BodyReplay base stop t42 [mark base 42] t43 := by
    have run := add_register_immediate (region _ k42 rfl) 42 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  exact ⟨r38.append (r39.append (r40.append (r41.append (r42)))),k43⟩

def fromRecordTrace (base : Address) := [mark base 45, mark base 46, mark base 47, mark base 48]

def fromRecordState (base v26 : Address) (s : Machine) :=
  let t46 := advanceData s (sitePC base 46) .x17 4096
  let t47 := advanceData t46 (sitePC base 47) .x17 2296
  let t48 := advanceData t47 (sitePC base 48) .x18 (v26 + 2296)
  let t49 := advanceData t48 (sitePC base 49) .x21 1
  t49

theorem fromRecord_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 45))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (fromRecordTrace base) (fromRecordState base v26 s) ∧
      Kept s (fromRecordState base v26 s) := by
  let t46 := advanceData s (sitePC base 46) .x17 4096
  let t47 := advanceData t46 (sitePC base 47) .x17 2296
  let t48 := advanceData t47 (sitePC base 48) .x18 (v26 + 2296)
  let t49 := advanceData t48 (sitePC base 49) .x21 1
  have k46 : Kept s t46 := advance_kept (.refl s) _ _ _ rfl
  have k47 : Kept s t47 := advance_kept k46 _ _ _ rfl
  have k48 : Kept s t48 := advance_kept k47 _ _ _ rfl
  have k49 : Kept s t49 := advance_kept k48 _ _ _ rfl
  have r45 : BodyReplay base stop s [mark base 45] t46 := by
    have run := upper_register (region _ (.refl s) rfl) 45 pc
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have r46 : BodyReplay base stop t46 [mark base 46] t47 := by
    have h17 : t46.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k46 rfl) 46 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1800) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] t48 := by
    have h26 : t47.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t47.regs.get? .x17 = some 2296 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k47 rfl) 47 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 18) v26 2296 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop t48 [mark base 48] t49 := by
    have run := add_register_immediate (region _ k48 rfl) 48 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  exact ⟨r45.append (r46.append (r47.append (r48))),k49⟩

def nodeArgsTrace (base : Address) := [mark base 50, mark base 51]

def nodeArgsState (base v26 v20 : Address) (s : Machine) :=
  let t51 := advanceData s (sitePC base 51) .x10 v26
  let t52 := advanceData t51 (sitePC base 52) .x11 v20
  t52

theorem nodeArgs_run {p : Placement} {s : Machine} {base stop v26 v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (nodeArgsTrace base) (nodeArgsState base v26 v20 s) ∧
      Kept s (nodeArgsState base v26 v20 s) := by
  let t51 := advanceData s (sitePC base 51) .x10 v26
  let t52 := advanceData t51 (sitePC base 52) .x11 v20
  have k51 : Kept s t51 := advance_kept (.refl s) _ _ _ rfl
  have k52 : Kept s t52 := advance_kept k51 _ _ _ rfl
  have r50 : BodyReplay base stop s [mark base 50] t51 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 50 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  have r51 : BodyReplay base stop t51 [mark base 51] t52 := by
    have h20 : t51.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20)
    have run := move_register (region _ k51 rfl) 51 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h20
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  exact ⟨r50.append (r51),k52⟩

def fromCacheTrace (base : Address) := [mark base 54]

def fromCacheState (base v10 : Address) (s : Machine) :=
  let t55 := advanceData s (sitePC base 55) .x18 (v10 + 32)
  t55

theorem fromCache_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (fromCacheTrace base) (fromCacheState base v10 s) ∧
      Kept s (fromCacheState base v10 s) := by
  let t55 := advanceData s (sitePC base 55) .x18 (v10 + 32)
  have k55 : Kept s t55 := advance_kept (.refl s) _ _ _ rfl
  have r54 : BodyReplay base stop s [mark base 54] t55 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := add_register_immediate (region _ (.refl s) rfl) 54 pc
      (.Regidx 10) (.Regidx 18) (32) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  exact ⟨r54,k55⟩

def verifyArgsTrace (base : Address) := [mark base 55, mark base 56, mark base 57, mark base 58, mark base 59, mark base 60, mark base 61]

def verifyArgsState (base v18 v9 v26 v19 : Address) (s : Machine) :=
  let t56 := advanceData s (sitePC base 56) .x10 v18
  let t57 := advanceData t56 (sitePC base 57) .x11 (v9 + 72)
  let t58 := advanceData t57 (sitePC base 58) .x12 (v26 + 136)
  let t59 := advanceData t58 (sitePC base 59) .x13 (v19 + 72)
  let t60 := advanceData t59 (sitePC base 60) .x17 12288
  let t61 := advanceData t60 (sitePC base 61) .x17 11016
  let t62 := advanceData t61 (sitePC base 62) .x14 (v26 + 11016)
  t62

theorem verifyArgs_run {p : Placement} {s : Machine} {base stop v18 v9 v26 v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg18 : s.regs.get? .x18 = some v18)
    (arg9 : s.regs.get? .x9 = some v9)
    (arg26 : s.regs.get? .x26 = some v26)
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (verifyArgsTrace base) (verifyArgsState base v18 v9 v26 v19 s) ∧
      Kept s (verifyArgsState base v18 v9 v26 v19 s) := by
  let t56 := advanceData s (sitePC base 56) .x10 v18
  let t57 := advanceData t56 (sitePC base 57) .x11 (v9 + 72)
  let t58 := advanceData t57 (sitePC base 58) .x12 (v26 + 136)
  let t59 := advanceData t58 (sitePC base 59) .x13 (v19 + 72)
  let t60 := advanceData t59 (sitePC base 60) .x17 12288
  let t61 := advanceData t60 (sitePC base 61) .x17 11016
  let t62 := advanceData t61 (sitePC base 62) .x14 (v26 + 11016)
  have k56 : Kept s t56 := advance_kept (.refl s) _ _ _ rfl
  have k57 : Kept s t57 := advance_kept k56 _ _ _ rfl
  have k58 : Kept s t58 := advance_kept k57 _ _ _ rfl
  have k59 : Kept s t59 := advance_kept k58 _ _ _ rfl
  have k60 : Kept s t60 := advance_kept k59 _ _ _ rfl
  have k61 : Kept s t61 := advance_kept k60 _ _ _ rfl
  have k62 : Kept s t62 := advance_kept k61 _ _ _ rfl
  have r55 : BodyReplay base stop s [mark base 55] t56 := by
    have h18 : s.regs.get? .x18 = some v18 :=
      arg18
    have run := move_register (region _ (.refl s) rfl) 55 pc
      (.Regidx 18) (.Regidx 10) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have r56 : BodyReplay base stop t56 [mark base 56] t57 := by
    have h9 : t56.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9)
    have run := add_register_immediate (region _ k56 rfl) 56 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) (72) v9 rfl h9
    rw [registerStep,fallPC,pc_add _ 56 57 _ rfl] at run
    exact run
  have r57 : BodyReplay base stop t57 [mark base 57] t58 := by
    have h26 : t57.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have run := add_register_immediate (region _ k57 rfl) 57 (read_put _ _ _)
      (.Regidx 26) (.Regidx 12) (136) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have r58 : BodyReplay base stop t58 [mark base 58] t59 := by
    have h19 : t58.regs.get? .x19 = some v19 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg19)))
    have run := add_register_immediate (region _ k58 rfl) 58 (read_put _ _ _)
      (.Regidx 19) (.Regidx 13) (72) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have r59 : BodyReplay base stop t59 [mark base 59] t60 := by
    have run := upper_register (region _ k59 rfl) 59 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have r60 : BodyReplay base stop t60 [mark base 60] t61 := by
    have h17 : t60.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k60 rfl) 60 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1272) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have r61 : BodyReplay base stop t61 [mark base 61] t62 := by
    have h26 : t61.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))))
    have h17 : t61.regs.get? .x17 = some 11016 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k61 rfl) 61 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 14) v26 11016 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 61 62 _ rfl] at run
    exact run
  exact ⟨r55.append (r56.append (r57.append (r58.append (r59.append (r60.append (r61)))))),k62⟩

def resultAddrTrace (base : Address) := [mark base 64, mark base 65, mark base 66]

def resultAddrState (base v26 : Address) (s : Machine) :=
  let t65 := advanceData s (sitePC base 65) .x17 12288
  let t66 := advanceData t65 (sitePC base 66) .x17 11016
  let t67 := advanceData t66 (sitePC base 67) .x5 (v26 + 11016)
  t67

theorem resultAddr_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (resultAddrTrace base) (resultAddrState base v26 s) ∧
      Kept s (resultAddrState base v26 s) := by
  let t65 := advanceData s (sitePC base 65) .x17 12288
  let t66 := advanceData t65 (sitePC base 66) .x17 11016
  let t67 := advanceData t66 (sitePC base 67) .x5 (v26 + 11016)
  have k65 : Kept s t65 := advance_kept (.refl s) _ _ _ rfl
  have k66 : Kept s t66 := advance_kept k65 _ _ _ rfl
  have k67 : Kept s t67 := advance_kept k66 _ _ _ rfl
  have r64 : BodyReplay base stop s [mark base 64] t65 := by
    have run := upper_register (region _ (.refl s) rfl) 64 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  have r65 : BodyReplay base stop t65 [mark base 65] t66 := by
    have h17 : t65.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k65 rfl) 65 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1272) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have r66 : BodyReplay base stop t66 [mark base 66] t67 := by
    have h26 : t66.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t66.regs.get? .x17 = some 11016 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k66 rfl) 66 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) v26 11016 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  exact ⟨r64.append (r65.append (r66)),k67⟩

def senderArgsTrace (base : Address) := [mark base 70, mark base 71, mark base 72, mark base 73, mark base 74]

def senderArgsState (base v26 v20 : Address) (s : Machine) :=
  let t71 := advanceData s (sitePC base 71) .x17 12288
  let t72 := advanceData t71 (sitePC base 72) .x17 11024
  let t73 := advanceData t72 (sitePC base 73) .x10 (v26 + 11024)
  let t74 := advanceData t73 (sitePC base 74) .x11 v20
  let t75 := advanceData t74 (sitePC base 75) .x12 32
  t75

theorem senderArgs_run {p : Placement} {s : Machine} {base stop v26 v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 70))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (senderArgsTrace base) (senderArgsState base v26 v20 s) ∧
      Kept s (senderArgsState base v26 v20 s) := by
  let t71 := advanceData s (sitePC base 71) .x17 12288
  let t72 := advanceData t71 (sitePC base 72) .x17 11024
  let t73 := advanceData t72 (sitePC base 73) .x10 (v26 + 11024)
  let t74 := advanceData t73 (sitePC base 74) .x11 v20
  let t75 := advanceData t74 (sitePC base 75) .x12 32
  have k71 : Kept s t71 := advance_kept (.refl s) _ _ _ rfl
  have k72 : Kept s t72 := advance_kept k71 _ _ _ rfl
  have k73 : Kept s t73 := advance_kept k72 _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have k75 : Kept s t75 := advance_kept k74 _ _ _ rfl
  have r70 : BodyReplay base stop s [mark base 70] t71 := by
    have run := upper_register (region _ (.refl s) rfl) 70 pc
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  have r71 : BodyReplay base stop t71 [mark base 71] t72 := by
    have h17 : t71.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k71 rfl) 71 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1264) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 71 72 _ rfl] at run
    exact run
  have r72 : BodyReplay base stop t72 [mark base 72] t73 := by
    have h26 : t72.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t72.regs.get? .x17 = some 11024 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k72 rfl) 72 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 10) v26 11024 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have h20 : t73.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20)))
    have run := move_register (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h20
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have r74 : BodyReplay base stop t74 [mark base 74] t75 := by
    have run := add_register_immediate (region _ k74 rfl) 74 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 74 75 _ rfl] at run
    exact run
  exact ⟨r70.append (r71.append (r72.append (r73.append (r74)))),k75⟩

def recipientArgsTrace (base : Address) := [mark base 76, mark base 77]

def recipientArgsState (base v19 : Address) (s : Machine) :=
  let t77 := advanceData s (sitePC base 77) .x11 (v19 + 72)
  let t78 := advanceData t77 (sitePC base 78) .x12 32
  t78

theorem recipientArgs_run {p : Placement} {s : Machine} {base stop v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76))
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (recipientArgsTrace base) (recipientArgsState base v19 s) ∧
      Kept s (recipientArgsState base v19 s) := by
  let t77 := advanceData s (sitePC base 77) .x11 (v19 + 72)
  let t78 := advanceData t77 (sitePC base 78) .x12 32
  have k77 : Kept s t77 := advance_kept (.refl s) _ _ _ rfl
  have k78 : Kept s t78 := advance_kept k77 _ _ _ rfl
  have r76 : BodyReplay base stop s [mark base 76] t77 := by
    have h19 : s.regs.get? .x19 = some v19 :=
      arg19
    have run := add_register_immediate (region _ (.refl s) rfl) 76 pc
      (.Regidx 19) (.Regidx 11) (72) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  have r77 : BodyReplay base stop t77 [mark base 77] t78 := by
    have run := add_register_immediate (region _ k77 rfl) 77 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  exact ⟨r76.append (r77),k78⟩

def deriveArgsTrace (base : Address) := [mark base 79, mark base 80, mark base 81, mark base 82, mark base 83, mark base 84, mark base 85, mark base 86, mark base 87]

def deriveArgsState (base v19 v26 v9 : Address) (s : Machine) :=
  let t80 := advanceData s (sitePC base 80) .x10 v19
  let t81 := advanceData t80 (sitePC base 81) .x11 (v26 + 296)
  let t82 := advanceData t81 (sitePC base 82) .x12 (v9 + 72)
  let t83 := advanceData t82 (sitePC base 83) .x17 12288
  let t84 := advanceData t83 (sitePC base 84) .x17 11024
  let t85 := advanceData t84 (sitePC base 85) .x13 (v26 + 11024)
  let t86 := advanceData t85 (sitePC base 86) .x17 12288
  let t87 := advanceData t86 (sitePC base 87) .x17 13064
  let t88 := advanceData t87 (sitePC base 88) .x14 (v26 + 13064)
  t88

theorem deriveArgs_run {p : Placement} {s : Machine} {base stop v19 v26 v9 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 79))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg26 : s.regs.get? .x26 = some v26)
    (arg9 : s.regs.get? .x9 = some v9) :
    BodyReplay base stop s (deriveArgsTrace base) (deriveArgsState base v19 v26 v9 s) ∧
      Kept s (deriveArgsState base v19 v26 v9 s) := by
  let t80 := advanceData s (sitePC base 80) .x10 v19
  let t81 := advanceData t80 (sitePC base 81) .x11 (v26 + 296)
  let t82 := advanceData t81 (sitePC base 82) .x12 (v9 + 72)
  let t83 := advanceData t82 (sitePC base 83) .x17 12288
  let t84 := advanceData t83 (sitePC base 84) .x17 11024
  let t85 := advanceData t84 (sitePC base 85) .x13 (v26 + 11024)
  let t86 := advanceData t85 (sitePC base 86) .x17 12288
  let t87 := advanceData t86 (sitePC base 87) .x17 13064
  let t88 := advanceData t87 (sitePC base 88) .x14 (v26 + 13064)
  have k80 : Kept s t80 := advance_kept (.refl s) _ _ _ rfl
  have k81 : Kept s t81 := advance_kept k80 _ _ _ rfl
  have k82 : Kept s t82 := advance_kept k81 _ _ _ rfl
  have k83 : Kept s t83 := advance_kept k82 _ _ _ rfl
  have k84 : Kept s t84 := advance_kept k83 _ _ _ rfl
  have k85 : Kept s t85 := advance_kept k84 _ _ _ rfl
  have k86 : Kept s t86 := advance_kept k85 _ _ _ rfl
  have k87 : Kept s t87 := advance_kept k86 _ _ _ rfl
  have k88 : Kept s t88 := advance_kept k87 _ _ _ rfl
  have r79 : BodyReplay base stop s [mark base 79] t80 := by
    have h19 : s.regs.get? .x19 = some v19 :=
      arg19
    have run := move_register (region _ (.refl s) rfl) 79 pc
      (.Regidx 19) (.Regidx 10) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 79 80 _ rfl] at run
    exact run
  have r80 : BodyReplay base stop t80 [mark base 80] t81 := by
    have h26 : t80.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)
    have run := add_register_immediate (region _ k80 rfl) 80 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) (296) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have r81 : BodyReplay base stop t81 [mark base 81] t82 := by
    have h9 : t81.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9))
    have run := add_register_immediate (region _ k81 rfl) 81 (read_put _ _ _)
      (.Regidx 9) (.Regidx 12) (72) v9 rfl h9
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  have r82 : BodyReplay base stop t82 [mark base 82] t83 := by
    have run := upper_register (region _ k82 rfl) 82 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 82 83 _ rfl] at run
    exact run
  have r83 : BodyReplay base stop t83 [mark base 83] t84 := by
    have h17 : t83.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k83 rfl) 83 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1264) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 83 84 _ rfl] at run
    exact run
  have r84 : BodyReplay base stop t84 [mark base 84] t85 := by
    have h26 : t84.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))))
    have h17 : t84.regs.get? .x17 = some 11024 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k84 rfl) 84 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 13) v26 11024 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have r85 : BodyReplay base stop t85 [mark base 85] t86 := by
    have run := upper_register (region _ k85 rfl) 85 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 85 86 _ rfl] at run
    exact run
  have r86 : BodyReplay base stop t86 [mark base 86] t87 := by
    have h17 : t86.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k86 rfl) 86 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (776) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    exact run
  have r87 : BodyReplay base stop t87 [mark base 87] t88 := by
    have h26 : t87.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))))))
    have h17 : t87.regs.get? .x17 = some 13064 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k87 rfl) 87 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 14) v26 13064 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 87 88 _ rfl] at run
    exact run
  exact ⟨r79.append (r80.append (r81.append (r82.append (r83.append (r84.append (r85.append (r86.append (r87)))))))),k88⟩

def openArgsTrace (base : Address) := [mark base 90, mark base 91, mark base 92, mark base 93, mark base 94, mark base 95, mark base 96, mark base 97, mark base 98, mark base 99]

def openArgsState (base v26 : Address) (s : Machine) :=
  let t91 := advanceData s (sitePC base 91) .x10 (v26 + 136)
  let t92 := advanceData t91 (sitePC base 92) .x17 12288
  let t93 := advanceData t92 (sitePC base 93) .x17 13064
  let t94 := advanceData t93 (sitePC base 94) .x11 (v26 + 13064)
  let t95 := advanceData t94 (sitePC base 95) .x17 8192
  let t96 := advanceData t95 (sitePC base 96) .x17 8080
  let t97 := advanceData t96 (sitePC base 97) .x12 (v26 + 8080)
  let t98 := advanceData t97 (sitePC base 98) .x17 4096
  let t99 := advanceData t98 (sitePC base 99) .x17 5472
  let t100 := advanceData t99 (sitePC base 100) .x13 (v26 + 5472)
  t100

theorem openArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 90))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (openArgsTrace base) (openArgsState base v26 s) ∧
      Kept s (openArgsState base v26 s) := by
  let t91 := advanceData s (sitePC base 91) .x10 (v26 + 136)
  let t92 := advanceData t91 (sitePC base 92) .x17 12288
  let t93 := advanceData t92 (sitePC base 93) .x17 13064
  let t94 := advanceData t93 (sitePC base 94) .x11 (v26 + 13064)
  let t95 := advanceData t94 (sitePC base 95) .x17 8192
  let t96 := advanceData t95 (sitePC base 96) .x17 8080
  let t97 := advanceData t96 (sitePC base 97) .x12 (v26 + 8080)
  let t98 := advanceData t97 (sitePC base 98) .x17 4096
  let t99 := advanceData t98 (sitePC base 99) .x17 5472
  let t100 := advanceData t99 (sitePC base 100) .x13 (v26 + 5472)
  have k91 : Kept s t91 := advance_kept (.refl s) _ _ _ rfl
  have k92 : Kept s t92 := advance_kept k91 _ _ _ rfl
  have k93 : Kept s t93 := advance_kept k92 _ _ _ rfl
  have k94 : Kept s t94 := advance_kept k93 _ _ _ rfl
  have k95 : Kept s t95 := advance_kept k94 _ _ _ rfl
  have k96 : Kept s t96 := advance_kept k95 _ _ _ rfl
  have k97 : Kept s t97 := advance_kept k96 _ _ _ rfl
  have k98 : Kept s t98 := advance_kept k97 _ _ _ rfl
  have k99 : Kept s t99 := advance_kept k98 _ _ _ rfl
  have k100 : Kept s t100 := advance_kept k99 _ _ _ rfl
  have r90 : BodyReplay base stop s [mark base 90] t91 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := add_register_immediate (region _ (.refl s) rfl) 90 pc
      (.Regidx 26) (.Regidx 10) (136) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 90 91 _ rfl] at run
    exact run
  have r91 : BodyReplay base stop t91 [mark base 91] t92 := by
    have run := upper_register (region _ k91 rfl) 91 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 91 92 _ rfl] at run
    exact run
  have r92 : BodyReplay base stop t92 [mark base 92] t93 := by
    have h17 : t92.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k92 rfl) 92 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (776) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 92 93 _ rfl] at run
    exact run
  have r93 : BodyReplay base stop t93 [mark base 93] t94 := by
    have h26 : t93.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))
    have h17 : t93.regs.get? .x17 = some 13064 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k93 rfl) 93 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) v26 13064 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 93 94 _ rfl] at run
    exact run
  have r94 : BodyReplay base stop t94 [mark base 94] t95 := by
    have run := upper_register (region _ k94 rfl) 94 (read_put _ _ _)
      2 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 94 95 _ rfl] at run
    exact run
  have r95 : BodyReplay base stop t95 [mark base 95] t96 := by
    have h17 : t95.regs.get? .x17 = some 8192 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k95 rfl) 95 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-112) 8192 rfl h17
    rw [registerStep,fallPC,pc_add _ 95 96 _ rfl] at run
    exact run
  have r96 : BodyReplay base stop t96 [mark base 96] t97 := by
    have h26 : t96.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))))
    have h17 : t96.regs.get? .x17 = some 8080 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k96 rfl) 96 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 12) v26 8080 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 96 97 _ rfl] at run
    exact run
  have r97 : BodyReplay base stop t97 [mark base 97] t98 := by
    have run := upper_register (region _ k97 rfl) 97 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 97 98 _ rfl] at run
    exact run
  have r98 : BodyReplay base stop t98 [mark base 98] t99 := by
    have h17 : t98.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k98 rfl) 98 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1376) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 98 99 _ rfl] at run
    exact run
  have r99 : BodyReplay base stop t99 [mark base 99] t100 := by
    have h26 : t99.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))))))))
    have h17 : t99.regs.get? .x17 = some 5472 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k99 rfl) 99 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 13) v26 5472 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 99 100 _ rfl] at run
    exact run
  exact ⟨r90.append (r91.append (r92.append (r93.append (r94.append (r95.append (r96.append (r97.append (r98.append (r99))))))))),k100⟩

def putArgsTrace (base : Address) := [mark base 102, mark base 103, mark base 104, mark base 105, mark base 106, mark base 107, mark base 108, mark base 109, mark base 110]

def putArgsState (base v26 v20 : Address) (s : Machine) :=
  let t103 := advanceData s (sitePC base 103) .x10 v26
  let t104 := advanceData t103 (sitePC base 104) .x11 v20
  let t105 := advanceData t104 (sitePC base 105) .x12 (v26 + 32)
  let t106 := advanceData t105 (sitePC base 106) .x17 12288
  let t107 := advanceData t106 (sitePC base 107) .x17 13080
  let t108 := advanceData t107 (sitePC base 108) .x13 (v26 + 13080)
  let t109 := advanceData t108 (sitePC base 109) .x17 12288
  let t110 := advanceData t109 (sitePC base 110) .x17 13064
  let t111 := advanceData t110 (sitePC base 111) .x14 (v26 + 13064)
  t111

theorem putArgs_run {p : Placement} {s : Machine} {base stop v26 v20 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 102))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg20 : s.regs.get? .x20 = some v20) :
    BodyReplay base stop s (putArgsTrace base) (putArgsState base v26 v20 s) ∧
      Kept s (putArgsState base v26 v20 s) := by
  let t103 := advanceData s (sitePC base 103) .x10 v26
  let t104 := advanceData t103 (sitePC base 104) .x11 v20
  let t105 := advanceData t104 (sitePC base 105) .x12 (v26 + 32)
  let t106 := advanceData t105 (sitePC base 106) .x17 12288
  let t107 := advanceData t106 (sitePC base 107) .x17 13080
  let t108 := advanceData t107 (sitePC base 108) .x13 (v26 + 13080)
  let t109 := advanceData t108 (sitePC base 109) .x17 12288
  let t110 := advanceData t109 (sitePC base 110) .x17 13064
  let t111 := advanceData t110 (sitePC base 111) .x14 (v26 + 13064)
  have k103 : Kept s t103 := advance_kept (.refl s) _ _ _ rfl
  have k104 : Kept s t104 := advance_kept k103 _ _ _ rfl
  have k105 : Kept s t105 := advance_kept k104 _ _ _ rfl
  have k106 : Kept s t106 := advance_kept k105 _ _ _ rfl
  have k107 : Kept s t107 := advance_kept k106 _ _ _ rfl
  have k108 : Kept s t108 := advance_kept k107 _ _ _ rfl
  have k109 : Kept s t109 := advance_kept k108 _ _ _ rfl
  have k110 : Kept s t110 := advance_kept k109 _ _ _ rfl
  have k111 : Kept s t111 := advance_kept k110 _ _ _ rfl
  have r102 : BodyReplay base stop s [mark base 102] t103 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 102 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 102 103 _ rfl] at run
    exact run
  have r103 : BodyReplay base stop t103 [mark base 103] t104 := by
    have h20 : t103.regs.get? .x20 = some v20 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg20)
    have run := move_register (region _ k103 rfl) 103 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h20
    rw [registerStep,fallPC,pc_add _ 103 104 _ rfl] at run
    exact run
  have r104 : BodyReplay base stop t104 [mark base 104] t105 := by
    have h26 : t104.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have run := add_register_immediate (region _ k104 rfl) 104 (read_put _ _ _)
      (.Regidx 26) (.Regidx 12) (32) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 104 105 _ rfl] at run
    exact run
  have r105 : BodyReplay base stop t105 [mark base 105] t106 := by
    have run := upper_register (region _ k105 rfl) 105 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 105 106 _ rfl] at run
    exact run
  have r106 : BodyReplay base stop t106 [mark base 106] t107 := by
    have h17 : t106.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k106 rfl) 106 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (792) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 106 107 _ rfl] at run
    exact run
  have r107 : BodyReplay base stop t107 [mark base 107] t108 := by
    have h26 : t107.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))))
    have h17 : t107.regs.get? .x17 = some 13080 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k107 rfl) 107 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 13) v26 13080 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 107 108 _ rfl] at run
    exact run
  have r108 : BodyReplay base stop t108 [mark base 108] t109 := by
    have run := upper_register (region _ k108 rfl) 108 (read_put _ _ _)
      3 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 108 109 _ rfl] at run
    exact run
  have r109 : BodyReplay base stop t109 [mark base 109] t110 := by
    have h17 : t109.regs.get? .x17 = some 12288 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k109 rfl) 109 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (776) 12288 rfl h17
    rw [registerStep,fallPC,pc_add _ 109 110 _ rfl] at run
    exact run
  have r110 : BodyReplay base stop t110 [mark base 110] t111 := by
    have h26 : t110.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))))))
    have h17 : t110.regs.get? .x17 = some 13064 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k110 rfl) 110 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 14) v26 13064 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 110 111 _ rfl] at run
    exact run
  exact ⟨r102.append (r103.append (r104.append (r105.append (r106.append (r107.append (r108.append (r109.append (r110)))))))),k111⟩

def addArgsTrace (base : Address) := [mark base 114, mark base 115, mark base 116, mark base 117, mark base 118]

def addArgsState (base v26 : Address) (s : Machine) :=
  let t115 := advanceData s (sitePC base 115) .x10 v26
  let t116 := advanceData t115 (sitePC base 116) .x17 4096
  let t117 := advanceData t116 (sitePC base 117) .x17 2264
  let t118 := advanceData t117 (sitePC base 118) .x11 (v26 + 2264)
  let t119 := advanceData t118 (sitePC base 119) .x12 (v26 + 336)
  t119

theorem addArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 114))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (addArgsTrace base) (addArgsState base v26 s) ∧
      Kept s (addArgsState base v26 s) := by
  let t115 := advanceData s (sitePC base 115) .x10 v26
  let t116 := advanceData t115 (sitePC base 116) .x17 4096
  let t117 := advanceData t116 (sitePC base 117) .x17 2264
  let t118 := advanceData t117 (sitePC base 118) .x11 (v26 + 2264)
  let t119 := advanceData t118 (sitePC base 119) .x12 (v26 + 336)
  have k115 : Kept s t115 := advance_kept (.refl s) _ _ _ rfl
  have k116 : Kept s t116 := advance_kept k115 _ _ _ rfl
  have k117 : Kept s t117 := advance_kept k116 _ _ _ rfl
  have k118 : Kept s t118 := advance_kept k117 _ _ _ rfl
  have k119 : Kept s t119 := advance_kept k118 _ _ _ rfl
  have r114 : BodyReplay base stop s [mark base 114] t115 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 114 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 114 115 _ rfl] at run
    exact run
  have r115 : BodyReplay base stop t115 [mark base 115] t116 := by
    have run := upper_register (region _ k115 rfl) 115 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 115 116 _ rfl] at run
    exact run
  have r116 : BodyReplay base stop t116 [mark base 116] t117 := by
    have h17 : t116.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k116 rfl) 116 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-1832) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 116 117 _ rfl] at run
    exact run
  have r117 : BodyReplay base stop t117 [mark base 117] t118 := by
    have h26 : t117.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))
    have h17 : t117.regs.get? .x17 = some 2264 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k117 rfl) 117 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) v26 2264 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 117 118 _ rfl] at run
    exact run
  have r118 : BodyReplay base stop t118 [mark base 118] t119 := by
    have h26 : t118.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))))
    have run := add_register_immediate (region _ k118 rfl) 118 (read_put _ _ _)
      (.Regidx 26) (.Regidx 12) (336) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 118 119 _ rfl] at run
    exact run
  exact ⟨r114.append (r115.append (r116.append (r117.append (r118)))),k119⟩

def dispatchArgsTrace (base : Address) := [mark base 120]

def dispatchArgsState (base v26 : Address) (s : Machine) :=
  let t121 := advanceData s (sitePC base 121) .x10 v26
  t121

theorem dispatchArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 120))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (dispatchArgsTrace base) (dispatchArgsState base v26 s) ∧
      Kept s (dispatchArgsState base v26 s) := by
  let t121 := advanceData s (sitePC base 121) .x10 v26
  have k121 : Kept s t121 := advance_kept (.refl s) _ _ _ rfl
  have r120 : BodyReplay base stop s [mark base 120] t121 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 120 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 120 121 _ rfl] at run
    exact run
  exact ⟨r120,k121⟩

def expectedOneTrace (base : Address) := [mark base 68]

def expectedOneState (base : Address) (s : Machine) :=
  let t69 := advanceData s (sitePC base 69) .x17 1
  t69

theorem expectedOne_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68)) :
    BodyReplay base stop s (expectedOneTrace base) (expectedOneState base s) ∧
      Kept s (expectedOneState base s) := by
  let t69 := advanceData s (sitePC base 69) .x17 1
  have k69 : Kept s t69 := advance_kept (.refl s) _ _ _ rfl
  have r68 : BodyReplay base stop s [mark base 68] t69 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 68 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
    exact run
  exact ⟨r68,k69⟩

end Discv5.OnHandshake.RISCV64
