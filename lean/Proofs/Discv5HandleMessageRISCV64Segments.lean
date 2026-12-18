import Proofs.Discv5HandleMessageRISCV64Gates

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def plainTrace (base : Address) := [mark base 14, mark base 15, mark base 16, mark base 17]

def plainState (base v10 : Address) (s : Machine) :=
  let t15 := advanceData s (sitePC base 15) .x26 v10
  let t16 := advanceData t15 (sitePC base 16) .x17 4096
  let t17 := advanceData t16 (sitePC base 17) .x17 5472
  let t18 := advanceData t17 (sitePC base 18) .x9 (v10 + 5472)
  t18

theorem plain_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (plainTrace base) (plainState base v10 s) ∧ Kept s (plainState base v10 s) := by
  let t15 := advanceData s (sitePC base 15) .x26 v10
  let t16 := advanceData t15 (sitePC base 16) .x17 4096
  let t17 := advanceData t16 (sitePC base 17) .x17 5472
  let t18 := advanceData t17 (sitePC base 18) .x9 (v10 + 5472)
  have k15 : Kept s t15 := advance_kept (.refl s) _ _ _ rfl
  have k16 : Kept s t16 := advance_kept k15 _ _ _ rfl
  have k17 : Kept s t17 := advance_kept k16 _ _ _ rfl
  have k18 : Kept s t18 := advance_kept k17 _ _ _ rfl
  have r14 : BodyReplay base stop s [mark base 14] t15 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have r15 : BodyReplay base stop t15 [mark base 15] t16 := by
    have run := upper_register (region _ k15 rfl) 15 (read_put _ _ _)
      1 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have r16 : BodyReplay base stop t16 [mark base 16] t17 := by
    have h17 : t16.regs.get? .x17 = some 4096 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k16 rfl) 16 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1376) 4096 rfl h17
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have r17 : BodyReplay base stop t17 [mark base 17] t18 := by
    have h26 : t17.regs.get? .x26 = some v10 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_here _ _ _ _ (by decide))))
    have h17 : t17.regs.get? .x17 = some 5472 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k17 rfl) 17 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 9) v10 5472 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  exact ⟨r14.append (r15.append (r16.append (r17))),k18⟩

def countTrace (base v9 : Address) := [observe (sitePC base 18) (siteAt 18) (v9 + 16#64)]

def countState (base word : Address) (s : Machine) :=
  let t19 := advanceData s (sitePC base 19) .x18 word
  t19

theorem count_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 18))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v9 + 16#64))
    (data : mappedBytes (view p s) (v9 + 16#64) 8 = word) :
    BodyReplay base stop s (countTrace base v9) (countState base word s) ∧
      Kept s (countState base word s) := by
  let t19 := advanceData s (sitePC base 19) .x18 word
  have k19 : Kept s t19 := advance_kept (.refl s) _ _ _ rfl
  have r18 : BodyReplay base stop s [observe (sitePC base 18) (siteAt 18) (v9 + 16#64)] t19 := by
    have addr : effectiveAddress s (siteAt 18) = (v9 + 16#64) := by
      change (s.regs.get? .x9).getD 0 + 16#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 18) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 18 pc (.Regidx 9) (.Regidx 18) 16 v9 rfl arg9 input
    have loaded : mappedBytes (view p s) (v9 + (16 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 18 19 _ rfl] at path
    exact path
  exact ⟨r18,k19⟩

def payloadOffsetTrace (base v9 : Address) := [observe (sitePC base 21) (siteAt 21) (v9 + 8#64)]

def payloadOffsetState (base word : Address) (s : Machine) :=
  let t22 := advanceData s (sitePC base 22) .x5 word
  t22

theorem payloadOffset_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v9 + 8#64))
    (data : mappedBytes (view p s) (v9 + 8#64) 8 = word) :
    BodyReplay base stop s (payloadOffsetTrace base v9) (payloadOffsetState base word s) ∧
      Kept s (payloadOffsetState base word s) := by
  let t22 := advanceData s (sitePC base 22) .x5 word
  have k22 : Kept s t22 := advance_kept (.refl s) _ _ _ rfl
  have r21 : BodyReplay base stop s [observe (sitePC base 21) (siteAt 21) (v9 + 8#64)] t22 := by
    have addr : effectiveAddress s (siteAt 21) = (v9 + 8#64) := by
      change (s.regs.get? .x9).getD 0 + 8#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 21) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 21 pc (.Regidx 9) (.Regidx 5) 8 v9 rfl arg9 input
    have loaded : mappedBytes (view p s) (v9 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 21 22 _ rfl] at path
    exact path
  exact ⟨r21,k22⟩

def payloadBaseTrace (base : Address) := [mark base 22]

def payloadBaseState (base v9 v5 : Address) (s : Machine) :=
  let t23 := advanceData s (sitePC base 23) .x9 (v9 + v5)
  t23

theorem payloadBase_run {p : Placement} {s : Machine} {base stop v9 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg9 : s.regs.get? .x9 = some v9)
    (arg5 : s.regs.get? .x5 = some v5) :
    BodyReplay base stop s (payloadBaseTrace base) (payloadBaseState base v9 v5 s) ∧ Kept s (payloadBaseState base v9 v5 s) := by
  let t23 := advanceData s (sitePC base 23) .x9 (v9 + v5)
  have k23 : Kept s t23 := advance_kept (.refl s) _ _ _ rfl
  have r22 : BodyReplay base stop s [mark base 22] t23 := by
    have h9 : s.regs.get? .x9 = some v9 :=
      arg9
    have h5 : s.regs.get? .x5 = some v5 :=
      arg5
    have run := add_registers (region _ (.refl s) rfl) 22 pc
      (.Regidx 5) (.Regidx 9) (.Regidx 9) v9 v5 rfl h9 h5
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  exact ⟨r22,k23⟩

def messageTagTrace (base v9 : Address) := [observe (sitePC base 23) (siteAt 23) (v9 + 0#64)]

def messageTagState (base word : Address) (s : Machine) :=
  let t24 := advanceData s (sitePC base 24) .x20 word
  t24

theorem messageTag_run {p : Placement} {s : Machine} {base stop v9 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 23))
    (arg9 : s.regs.get? .x9 = some v9)
    (grant : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (v9 + 0#64))
    (data : (mappedBytes (view p s) (v9 + 0#64) 1).zeroExtend 64 = word) :
    BodyReplay base stop s (messageTagTrace base v9) (messageTagState base word s) ∧
      Kept s (messageTagState base word s) := by
  let t24 := advanceData s (sitePC base 24) .x20 word
  have k24 : Kept s t24 := advance_kept (.refl s) _ _ _ rfl
  have r23 : BodyReplay base stop s [observe (sitePC base 23) (siteAt 23) (v9 + 0#64)] t24 := by
    have addr : effectiveAddress s (siteAt 23) = (v9 + 0#64) := by
      change (s.regs.get? .x9).getD 0 + 0#64 = _
      rw [arg9]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 23) rfl) rfl
    have path := load_byte (region _ (.refl s) rfl) 23 pc (.Regidx 9) (.Regidx 20) 0 v9 rfl arg9 input
    have loaded : (mappedBytes (view p s) (v9 + (0 : BitVec 12).signExtend 64) 1).zeroExtend 64 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 23 24 _ rfl] at path
    exact path
  exact ⟨r23,k24⟩

def bodyTrace (base : Address) := [mark base 24, mark base 25, mark base 26, mark base 27]

def bodyState (base v26 v18 : Address) (s : Machine) :=
  let t25 := advanceData s (sitePC base 25) .x17 8192
  let t26 := advanceData t25 (sitePC base 26) .x17 9384
  let t27 := advanceData t26 (sitePC base 27) .x19 (v26 + 9384)
  let t28 := advanceData t27 (sitePC base 28) .x5 (v18 + (-1))
  t28

theorem body_run {p : Placement} {s : Machine} {base stop v26 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (bodyTrace base) (bodyState base v26 v18 s) ∧ Kept s (bodyState base v26 v18 s) := by
  let t25 := advanceData s (sitePC base 25) .x17 8192
  let t26 := advanceData t25 (sitePC base 26) .x17 9384
  let t27 := advanceData t26 (sitePC base 27) .x19 (v26 + 9384)
  let t28 := advanceData t27 (sitePC base 28) .x5 (v18 + (-1))
  have k25 : Kept s t25 := advance_kept (.refl s) _ _ _ rfl
  have k26 : Kept s t26 := advance_kept k25 _ _ _ rfl
  have k27 : Kept s t27 := advance_kept k26 _ _ _ rfl
  have k28 : Kept s t28 := advance_kept k27 _ _ _ rfl
  have r24 : BodyReplay base stop s [mark base 24] t25 := by
    have run := upper_register (region _ (.refl s) rfl) 24 pc
      2 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  have r25 : BodyReplay base stop t25 [mark base 25] t26 := by
    have h17 : t25.regs.get? .x17 = some 8192 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k25 rfl) 25 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1192) 8192 rfl h17
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have r26 : BodyReplay base stop t26 [mark base 26] t27 := by
    have h26 : t26.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t26.regs.get? .x17 = some 9384 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k26 rfl) 26 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 19) v26 9384 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have r27 : BodyReplay base stop t27 [mark base 27] t28 := by
    have h18 : t27.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18)))
    have run := add_register_immediate (region _ k27 rfl) 27 (read_put _ _ _)
      (.Regidx 18) (.Regidx 5) (-1) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  exact ⟨r24.append (r25.append (r26.append (r27))),k28⟩

def bodyLengthTrace (base v19 : Address) := [observe (sitePC base 28) (siteAt 28) (v19 + 16#64)]

def bodyLengthState (p : Placement) (base v19 v5 : Address) (s : Machine) :=
  let t29 := storedWord p base 28 s (v19 + 16#64) v5
  t29

theorem bodyLength_run {p : Placement} {s : Machine} {base stop v19 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 28)) (v19 + 16#64) (p.physical (v19 + 16#64)))
    (aligned : (v19 + 16#64).toNat % 8 = 0) :
    BodyReplay base stop s (bodyLengthTrace base v19) (bodyLengthState p base v19 v5 s) := by
  let t29 := storedWord p base 28 s (v19 + 16#64) v5
  have r28 : BodyReplay base stop s [observe (sitePC base 28) (siteAt 28) (v19 + 16#64)] t29 := by
    have addr : effectiveAddress s (siteAt 28) = (v19 + 16#64) := by
      change (s.regs.get? .x19).getD 0 + 16#64 = _
      rw [arg19]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 28 pc (.Regidx 5) (.Regidx 19) 16 v19 v5 rfl arg19 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r28

def capacityTrace (base : Address) := [mark base 29]

def capacityState (base : Address) (s : Machine) :=
  let t30 := advanceData s (sitePC base 30) .x17 1304
  t30

theorem capacity_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29)) :
    BodyReplay base stop s (capacityTrace base) (capacityState base s) ∧ Kept s (capacityState base s) := by
  let t30 := advanceData s (sitePC base 30) .x17 1304
  have k30 : Kept s t30 := advance_kept (.refl s) _ _ _ rfl
  have r29 : BodyReplay base stop s [mark base 29] t30 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 29 pc
      (.Regidx 0) (.Regidx 17) (1304) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  exact ⟨r29,k30⟩

def bodyCapacityTrace (base v19 : Address) := [observe (sitePC base 30) (siteAt 30) (v19 + 0#64)]

def bodyCapacityState (p : Placement) (base v19 v17 : Address) (s : Machine) :=
  let t31 := storedWord p base 30 s (v19 + 0#64) v17
  t31

theorem bodyCapacity_run {p : Placement} {s : Machine} {base stop v19 v17 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 30))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg17 : s.regs.get? .x17 = some v17)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 30)) (v19 + 0#64) (p.physical (v19 + 0#64)))
    (aligned : (v19 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (bodyCapacityTrace base v19) (bodyCapacityState p base v19 v17 s) := by
  let t31 := storedWord p base 30 s (v19 + 0#64) v17
  have r30 : BodyReplay base stop s [observe (sitePC base 30) (siteAt 30) (v19 + 0#64)] t31 := by
    have addr : effectiveAddress s (siteAt 30) = (v19 + 0#64) := by
      change (s.regs.get? .x19).getD 0 + 0#64 = _
      rw [arg19]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 30 pc (.Regidx 17) (.Regidx 19) 0 v19 v17 rfl arg19 arg17 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r30

def offsetValueTrace (base : Address) := [mark base 31]

def offsetValueState (base : Address) (s : Machine) :=
  let t32 := advanceData s (sitePC base 32) .x17 24
  t32

theorem offsetValue_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31)) :
    BodyReplay base stop s (offsetValueTrace base) (offsetValueState base s) ∧ Kept s (offsetValueState base s) := by
  let t32 := advanceData s (sitePC base 32) .x17 24
  have k32 : Kept s t32 := advance_kept (.refl s) _ _ _ rfl
  have r31 : BodyReplay base stop s [mark base 31] t32 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 31 pc
      (.Regidx 0) (.Regidx 17) (24) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  exact ⟨r31,k32⟩

def bodyOffsetTrace (base v19 : Address) := [observe (sitePC base 32) (siteAt 32) (v19 + 8#64)]

def bodyOffsetState (p : Placement) (base v19 v17 : Address) (s : Machine) :=
  let t33 := storedWord p base 32 s (v19 + 8#64) v17
  t33

theorem bodyOffset_run {p : Placement} {s : Machine} {base stop v19 v17 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg17 : s.regs.get? .x17 = some v17)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 32)) (v19 + 8#64) (p.physical (v19 + 8#64)))
    (aligned : (v19 + 8#64).toNat % 8 = 0) :
    BodyReplay base stop s (bodyOffsetTrace base v19) (bodyOffsetState p base v19 v17 s) := by
  let t33 := storedWord p base 32 s (v19 + 8#64) v17
  have r32 : BodyReplay base stop s [observe (sitePC base 32) (siteAt 32) (v19 + 8#64)] t33 := by
    have addr : effectiveAddress s (siteAt 32) = (v19 + 8#64) := by
      change (s.regs.get? .x19).getD 0 + 8#64 = _
      rw [arg19]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 32 pc (.Regidx 17) (.Regidx 19) 8 v19 v17 rfl arg19 arg17 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r32

def copyBodyArgsTrace (base : Address) := [mark base 33, mark base 34, mark base 35]

def copyBodyArgsState (base v19 v9 v18 : Address) (s : Machine) :=
  let t34 := advanceData s (sitePC base 34) .x10 (v19 + (24))
  let t35 := advanceData t34 (sitePC base 35) .x11 (v9 + (1))
  let t36 := advanceData t35 (sitePC base 36) .x12 (v18 + (-1))
  t36

theorem copyBodyArgs_run {p : Placement} {s : Machine} {base stop v19 v9 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg19 : s.regs.get? .x19 = some v19)
    (arg9 : s.regs.get? .x9 = some v9)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (copyBodyArgsTrace base) (copyBodyArgsState base v19 v9 v18 s) ∧ Kept s (copyBodyArgsState base v19 v9 v18 s) := by
  let t34 := advanceData s (sitePC base 34) .x10 (v19 + (24))
  let t35 := advanceData t34 (sitePC base 35) .x11 (v9 + (1))
  let t36 := advanceData t35 (sitePC base 36) .x12 (v18 + (-1))
  have k34 : Kept s t34 := advance_kept (.refl s) _ _ _ rfl
  have k35 : Kept s t35 := advance_kept k34 _ _ _ rfl
  have k36 : Kept s t36 := advance_kept k35 _ _ _ rfl
  have r33 : BodyReplay base stop s [mark base 33] t34 := by
    have h19 : s.regs.get? .x19 = some v19 :=
      arg19
    have run := add_register_immediate (region _ (.refl s) rfl) 33 pc
      (.Regidx 19) (.Regidx 10) (24) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  have r34 : BodyReplay base stop t34 [mark base 34] t35 := by
    have h9 : t34.regs.get? .x9 = some v9 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg9)
    have run := add_register_immediate (region _ k34 rfl) 34 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) (1) v9 rfl h9
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have r35 : BodyReplay base stop t35 [mark base 35] t36 := by
    have h18 : t35.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18))
    have run := add_register_immediate (region _ k35 rfl) 35 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) (-1) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  exact ⟨r33.append (r34.append (r35)),k36⟩

def itemsTrace (base : Address) := [mark base 37, mark base 38, mark base 39, mark base 40, mark base 41]

def itemsState (base v26 : Address) (s : Machine) :=
  let t38 := advanceData s (sitePC base 38) .x17 24576
  let t39 := advanceData t38 (sitePC base 39) .x17 23776
  let t40 := advanceData t39 (sitePC base 40) .x11 (v26 + 23776)
  let t41 := advanceData t40 (sitePC base 41) .x5 40960
  let t42 := advanceData t41 (sitePC base 42) .x5 40984
  t42

theorem items_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (itemsTrace base) (itemsState base v26 s) ∧ Kept s (itemsState base v26 s) := by
  let t38 := advanceData s (sitePC base 38) .x17 24576
  let t39 := advanceData t38 (sitePC base 39) .x17 23776
  let t40 := advanceData t39 (sitePC base 40) .x11 (v26 + 23776)
  let t41 := advanceData t40 (sitePC base 41) .x5 40960
  let t42 := advanceData t41 (sitePC base 42) .x5 40984
  have k38 : Kept s t38 := advance_kept (.refl s) _ _ _ rfl
  have k39 : Kept s t39 := advance_kept k38 _ _ _ rfl
  have k40 : Kept s t40 := advance_kept k39 _ _ _ rfl
  have k41 : Kept s t41 := advance_kept k40 _ _ _ rfl
  have k42 : Kept s t42 := advance_kept k41 _ _ _ rfl
  have r37 : BodyReplay base stop s [mark base 37] t38 := by
    have run := upper_register (region _ (.refl s) rfl) 37 pc
      6 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have r38 : BodyReplay base stop t38 [mark base 38] t39 := by
    have h17 : t38.regs.get? .x17 = some 24576 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k38 rfl) 38 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-800) 24576 rfl h17
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have r39 : BodyReplay base stop t39 [mark base 39] t40 := by
    have h26 : t39.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t39.regs.get? .x17 = some 23776 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k39 rfl) 39 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) v26 23776 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have r40 : BodyReplay base stop t40 [mark base 40] t41 := by
    have run := upper_register (region _ k40 rfl) 40 (read_put _ _ _)
      10 (.Regidx 5) rfl
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    have h5 : t41.regs.get? .x5 = some 40960 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k41 rfl) 41 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) (24) 40960 rfl h5
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  exact ⟨r37.append (r38.append (r39.append (r40.append (r41)))),k42⟩

def itemsCapacityTrace (base v11 : Address) := [observe (sitePC base 42) (siteAt 42) (v11 + 0#64)]

def itemsCapacityState (p : Placement) (base v11 v5 : Address) (s : Machine) :=
  let t43 := storedWord p base 42 s (v11 + 0#64) v5
  t43

theorem itemsCapacity_run {p : Placement} {s : Machine} {base stop v11 v5 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (arg11 : s.regs.get? .x11 = some v11)
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 42)) (v11 + 0#64) (p.physical (v11 + 0#64)))
    (aligned : (v11 + 0#64).toNat % 8 = 0) :
    BodyReplay base stop s (itemsCapacityTrace base v11) (itemsCapacityState p base v11 v5 s) := by
  let t43 := storedWord p base 42 s (v11 + 0#64) v5
  have r42 : BodyReplay base stop s [observe (sitePC base 42) (siteAt 42) (v11 + 0#64)] t43 := by
    have addr : effectiveAddress s (siteAt 42) = (v11 + 0#64) := by
      change (s.regs.get? .x11).getD 0 + 0#64 = _
      rw [arg11]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 42 pc (.Regidx 5) (.Regidx 11) 0 v11 v5 rfl arg11 arg5 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r42

def decodeArgsTrace (base : Address) := [mark base 43]

def decodeArgsState (base v19 : Address) (s : Machine) :=
  let t44 := advanceData s (sitePC base 44) .x10 v19
  t44

theorem decodeArgs_run {p : Placement} {s : Machine} {base stop v19 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (arg19 : s.regs.get? .x19 = some v19) :
    BodyReplay base stop s (decodeArgsTrace base) (decodeArgsState base v19 s) ∧ Kept s (decodeArgsState base v19 s) := by
  let t44 := advanceData s (sitePC base 44) .x10 v19
  have k44 : Kept s t44 := advance_kept (.refl s) _ _ _ rfl
  have r43 : BodyReplay base stop s [mark base 43] t44 := by
    have h19 : s.regs.get? .x19 = some v19 :=
      arg19
    have run := move_register (region _ (.refl s) rfl) 43 pc
      (.Regidx 19) (.Regidx 10) v19 rfl h19
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  exact ⟨r43,k44⟩

def tableBaseTrace (base : Address) := [mark base 46, mark base 47, mark base 48]

def tableBaseState (base v26 : Address) (s : Machine) :=
  let t47 := advanceData s (sitePC base 47) .x17 24576
  let t48 := advanceData t47 (sitePC base 48) .x17 23776
  let t49 := advanceData t48 (sitePC base 49) .x5 (v26 + 23776)
  t49

theorem tableBase_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (tableBaseTrace base) (tableBaseState base v26 s) ∧ Kept s (tableBaseState base v26 s) := by
  let t47 := advanceData s (sitePC base 47) .x17 24576
  let t48 := advanceData t47 (sitePC base 48) .x17 23776
  let t49 := advanceData t48 (sitePC base 49) .x5 (v26 + 23776)
  have k47 : Kept s t47 := advance_kept (.refl s) _ _ _ rfl
  have k48 : Kept s t48 := advance_kept k47 _ _ _ rfl
  have k49 : Kept s t49 := advance_kept k48 _ _ _ rfl
  have r46 : BodyReplay base stop s [mark base 46] t47 := by
    have run := upper_register (region _ (.refl s) rfl) 46 pc
      6 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] t48 := by
    have h17 : t47.regs.get? .x17 = some 24576 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k47 rfl) 47 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (-800) 24576 rfl h17
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have r48 : BodyReplay base stop t48 [mark base 48] t49 := by
    have h26 : t48.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26))
    have h17 : t48.regs.get? .x17 = some 23776 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k48 rfl) 48 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 5) v26 23776 rfl h26 h17
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  exact ⟨r46.append (r47.append (r48)),k49⟩

def rootOffsetTrace (base v5 : Address) := [observe (sitePC base 49) (siteAt 49) (v5 + 8#64)]

def rootOffsetState (base word : Address) (s : Machine) :=
  let t50 := advanceData s (sitePC base 50) .x6 word
  t50

theorem rootOffset_run {p : Placement} {s : Machine} {base stop v5 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 49))
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v5 + 8#64))
    (data : mappedBytes (view p s) (v5 + 8#64) 8 = word) :
    BodyReplay base stop s (rootOffsetTrace base v5) (rootOffsetState base word s) ∧
      Kept s (rootOffsetState base word s) := by
  let t50 := advanceData s (sitePC base 50) .x6 word
  have k50 : Kept s t50 := advance_kept (.refl s) _ _ _ rfl
  have r49 : BodyReplay base stop s [observe (sitePC base 49) (siteAt 49) (v5 + 8#64)] t50 := by
    have addr : effectiveAddress s (siteAt 49) = (v5 + 8#64) := by
      change (s.regs.get? .x5).getD 0 + 8#64 = _
      rw [arg5]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 49) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 49 pc (.Regidx 5) (.Regidx 6) 8 v5 rfl arg5 input
    have loaded : mappedBytes (view p s) (v5 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 49 50 _ rfl] at path
    exact path
  exact ⟨r49,k50⟩

def rootBaseTrace (base : Address) := [mark base 50]

def rootBaseState (base v5 v6 : Address) (s : Machine) :=
  let t51 := advanceData s (sitePC base 51) .x5 (v5 + v6)
  t51

theorem rootBase_run {p : Placement} {s : Machine} {base stop v5 v6 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 50))
    (arg5 : s.regs.get? .x5 = some v5)
    (arg6 : s.regs.get? .x6 = some v6) :
    BodyReplay base stop s (rootBaseTrace base) (rootBaseState base v5 v6 s) ∧ Kept s (rootBaseState base v5 v6 s) := by
  let t51 := advanceData s (sitePC base 51) .x5 (v5 + v6)
  have k51 : Kept s t51 := advance_kept (.refl s) _ _ _ rfl
  have r50 : BodyReplay base stop s [mark base 50] t51 := by
    have h5 : s.regs.get? .x5 = some v5 :=
      arg5
    have h6 : s.regs.get? .x6 = some v6 :=
      arg6
    have run := add_registers (region _ (.refl s) rfl) 50 pc
      (.Regidx 6) (.Regidx 5) (.Regidx 5) v5 v6 rfl h5 h6
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  exact ⟨r50,k51⟩

def rootKindTrace (base v5 : Address) := [observe (sitePC base 51) (siteAt 51) (v5 + 0#64)]

def rootKindState (base word : Address) (s : Machine) :=
  let t52 := advanceData s (sitePC base 52) .x6 word
  t52

theorem rootKind_run {p : Placement} {s : Machine} {base stop v5 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg5 : s.regs.get? .x5 = some v5)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v5 + 0#64))
    (data : mappedBytes (view p s) (v5 + 0#64) 8 = word) :
    BodyReplay base stop s (rootKindTrace base v5) (rootKindState base word s) ∧
      Kept s (rootKindState base word s) := by
  let t52 := advanceData s (sitePC base 52) .x6 word
  have k52 : Kept s t52 := advance_kept (.refl s) _ _ _ rfl
  have r51 : BodyReplay base stop s [observe (sitePC base 51) (siteAt 51) (v5 + 0#64)] t52 := by
    have addr : effectiveAddress s (siteAt 51) = (v5 + 0#64) := by
      change (s.regs.get? .x5).getD 0 + 0#64 = _
      rw [arg5]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 51) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 51 pc (.Regidx 5) (.Regidx 6) 0 v5 rfl arg5 input
    have loaded : mappedBytes (view p s) (v5 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 51 52 _ rfl] at path
    exact path
  exact ⟨r51,k52⟩

def fieldArgsTrace (base : Address) := [mark base 54, mark base 55]

def fieldArgsState (base v26 : Address) (s : Machine) :=
  let t55 := advanceData s (sitePC base 55) .x10 v26
  let t56 := advanceData t55 (sitePC base 56) .x11 0
  t56

theorem fieldArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 54))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (fieldArgsTrace base) (fieldArgsState base v26 s) ∧ Kept s (fieldArgsState base v26 s) := by
  let t55 := advanceData s (sitePC base 55) .x10 v26
  let t56 := advanceData t55 (sitePC base 56) .x11 0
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
    have run := add_register_immediate (region _ k55 rfl) 55 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) (0) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  exact ⟨r54.append (r55),k56⟩

def idBaseTrace (base : Address) := [mark base 58]

def idBaseState (base v10 : Address) (s : Machine) :=
  let t59 := advanceData s (sitePC base 59) .x21 v10
  t59

theorem idBase_run {p : Placement} {s : Machine} {base stop v10 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 58))
    (arg10 : s.regs.get? .x10 = some v10) :
    BodyReplay base stop s (idBaseTrace base) (idBaseState base v10 s) ∧ Kept s (idBaseState base v10 s) := by
  let t59 := advanceData s (sitePC base 59) .x21 v10
  have k59 : Kept s t59 := advance_kept (.refl s) _ _ _ rfl
  have r58 : BodyReplay base stop s [mark base 58] t59 := by
    have h10 : s.regs.get? .x10 = some v10 :=
      arg10
    have run := move_register (region _ (.refl s) rfl) 58 pc
      (.Regidx 10) (.Regidx 21) v10 rfl h10
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  exact ⟨r58,k59⟩

def idKindTrace (base v21 : Address) := [observe (sitePC base 59) (siteAt 59) (v21 + 0#64)]

def idKindState (base word : Address) (s : Machine) :=
  let t60 := advanceData s (sitePC base 60) .x5 word
  t60

theorem idKind_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 59))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 0#64))
    (data : mappedBytes (view p s) (v21 + 0#64) 8 = word) :
    BodyReplay base stop s (idKindTrace base v21) (idKindState base word s) ∧
      Kept s (idKindState base word s) := by
  let t60 := advanceData s (sitePC base 60) .x5 word
  have k60 : Kept s t60 := advance_kept (.refl s) _ _ _ rfl
  have r59 : BodyReplay base stop s [observe (sitePC base 59) (siteAt 59) (v21 + 0#64)] t60 := by
    have addr : effectiveAddress s (siteAt 59) = (v21 + 0#64) := by
      change (s.regs.get? .x21).getD 0 + 0#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 59) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 59 pc (.Regidx 21) (.Regidx 5) 0 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (0 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 59 60 _ rfl] at path
    exact path
  exact ⟨r59,k60⟩

def idLengthTrace (base v21 : Address) := [observe (sitePC base 62) (siteAt 62) (v21 + 16#64)]

def idLengthState (base word : Address) (s : Machine) :=
  let t63 := advanceData s (sitePC base 63) .x18 word
  t63

theorem idLength_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 62))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 16#64))
    (data : mappedBytes (view p s) (v21 + 16#64) 8 = word) :
    BodyReplay base stop s (idLengthTrace base v21) (idLengthState base word s) ∧
      Kept s (idLengthState base word s) := by
  let t63 := advanceData s (sitePC base 63) .x18 word
  have k63 : Kept s t63 := advance_kept (.refl s) _ _ _ rfl
  have r62 : BodyReplay base stop s [observe (sitePC base 62) (siteAt 62) (v21 + 16#64)] t63 := by
    have addr : effectiveAddress s (siteAt 62) = (v21 + 16#64) := by
      change (s.regs.get? .x21).getD 0 + 16#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 62) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 62 pc (.Regidx 21) (.Regidx 18) 16 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (16 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 62 63 _ rfl] at path
    exact path
  exact ⟨r62,k63⟩

def setLengthTrace (base v26 : Address) := [observe (sitePC base 65) (siteAt 65) (v26 + 72#64)]

def setLengthState (p : Placement) (base v26 v18 : Address) (s : Machine) :=
  let t66 := storedWord p base 65 s (v26 + 72#64) v18
  t66

theorem setLength_run {p : Placement} {s : Machine} {base stop v26 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (arg26 : s.regs.get? .x26 = some v26)
    (arg18 : s.regs.get? .x18 = some v18)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 65)) (v26 + 72#64) (p.physical (v26 + 72#64)))
    (aligned : (v26 + 72#64).toNat % 8 = 0) :
    BodyReplay base stop s (setLengthTrace base v26) (setLengthState p base v26 v18 s) := by
  let t66 := storedWord p base 65 s (v26 + 72#64) v18
  have r65 : BodyReplay base stop s [observe (sitePC base 65) (siteAt 65) (v26 + 72#64)] t66 := by
    have addr : effectiveAddress s (siteAt 65) = (v26 + 72#64) := by
      change (s.regs.get? .x26).getD 0 + 72#64 = _
      rw [arg26]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 65 pc (.Regidx 18) (.Regidx 26) 72 v26 v18 rfl arg26 arg18 grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r65

def clearIdTrace (base v26 : Address) := [observe (sitePC base 66) (siteAt 66) (v26 + 64#64)]

def clearIdState (p : Placement) (base v26 : Address) (s : Machine) :=
  let t67 := storedWord p base 66 s (v26 + 64#64) 0
  t67

theorem clearId_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 66))
    (arg26 : s.regs.get? .x26 = some v26)
    (grant : Discv5.Bucket.RISCV64.OrdinaryWordWrite (put s .nextPC (fallPC base 66)) (v26 + 64#64) (p.physical (v26 + 64#64)))
    (aligned : (v26 + 64#64).toNat % 8 = 0) :
    BodyReplay base stop s (clearIdTrace base v26) (clearIdState p base v26 s) := by
  let t67 := storedWord p base 66 s (v26 + 64#64) 0
  have r66 : BodyReplay base stop s [observe (sitePC base 66) (siteAt 66) (v26 + 64#64)] t67 := by
    have addr : effectiveAddress s (siteAt 66) = (v26 + 64#64) := by
      change (s.regs.get? .x26).getD 0 + 64#64 = _
      rw [arg26]
      rfl
    have path := store_dword (region _ (.refl s) rfl) 66 pc (.Regidx 0) (.Regidx 26) 64 v26 0 rfl arg26 rfl grant aligned
    dsimp only at path
    rw [observed,addr] at path
    exact path
  exact r66

def idDestTrace (base : Address) := [mark base 67]

def idDestState (base v26 : Address) (s : Machine) :=
  let t68 := advanceData s (sitePC base 68) .x10 (v26 + (64))
  t68

theorem idDest_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (idDestTrace base) (idDestState base v26 s) ∧ Kept s (idDestState base v26 s) := by
  let t68 := advanceData s (sitePC base 68) .x10 (v26 + (64))
  have k68 : Kept s t68 := advance_kept (.refl s) _ _ _ rfl
  have r67 : BodyReplay base stop s [mark base 67] t68 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := add_register_immediate (region _ (.refl s) rfl) 67 pc
      (.Regidx 26) (.Regidx 10) (64) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 67 68 _ rfl] at run
    exact run
  exact ⟨r67,k68⟩

def idOffsetTrace (base v21 : Address) := [observe (sitePC base 68) (siteAt 68) (v21 + 8#64)]

def idOffsetState (base word : Address) (s : Machine) :=
  let t69 := advanceData s (sitePC base 69) .x11 word
  t69

theorem idOffset_run {p : Placement} {s : Machine} {base stop v21 word : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68))
    (arg21 : s.regs.get? .x21 = some v21)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (v21 + 8#64))
    (data : mappedBytes (view p s) (v21 + 8#64) 8 = word) :
    BodyReplay base stop s (idOffsetTrace base v21) (idOffsetState base word s) ∧
      Kept s (idOffsetState base word s) := by
  let t69 := advanceData s (sitePC base 69) .x11 word
  have k69 : Kept s t69 := advance_kept (.refl s) _ _ _ rfl
  have r68 : BodyReplay base stop s [observe (sitePC base 68) (siteAt 68) (v21 + 8#64)] t69 := by
    have addr : effectiveAddress s (siteAt 68) = (v21 + 8#64) := by
      change (s.regs.get? .x21).getD 0 + 8#64 = _
      rw [arg21]
      rfl
    have input := grant _ (kept_put (.refl s) .nextPC (fallPC base 68) rfl) rfl
    have path := load_dword (region _ (.refl s) rfl) 68 pc (.Regidx 21) (.Regidx 11) 8 v21 rfl arg21 input
    have loaded : mappedBytes (view p s) (v21 + (8 : BitVec 12).signExtend 64) 8 = word := data
    dsimp only at path
    rw [observed,addr,loaded,registerStep,fallPC,pc_add _ 68 69 _ rfl] at path
    exact path
  exact ⟨r68,k69⟩

def copyIdArgsTrace (base : Address) := [mark base 69, mark base 70, mark base 71, mark base 72, mark base 73]

def copyIdArgsState (base v11 v26 v18 : Address) (s : Machine) :=
  let t70 := advanceData s (sitePC base 70) .x17 8192
  let t71 := advanceData t70 (sitePC base 71) .x17 9408
  let t72 := advanceData t71 (sitePC base 72) .x11 (v11 + 9408)
  let t73 := advanceData t72 (sitePC base 73) .x11 ((v11 + 9408) + v26)
  let t74 := advanceData t73 (sitePC base 74) .x12 v18
  t74

theorem copyIdArgs_run {p : Placement} {s : Machine} {base stop v11 v26 v18 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69))
    (arg11 : s.regs.get? .x11 = some v11)
    (arg26 : s.regs.get? .x26 = some v26)
    (arg18 : s.regs.get? .x18 = some v18) :
    BodyReplay base stop s (copyIdArgsTrace base) (copyIdArgsState base v11 v26 v18 s) ∧ Kept s (copyIdArgsState base v11 v26 v18 s) := by
  let t70 := advanceData s (sitePC base 70) .x17 8192
  let t71 := advanceData t70 (sitePC base 71) .x17 9408
  let t72 := advanceData t71 (sitePC base 72) .x11 (v11 + 9408)
  let t73 := advanceData t72 (sitePC base 73) .x11 ((v11 + 9408) + v26)
  let t74 := advanceData t73 (sitePC base 74) .x12 v18
  have k70 : Kept s t70 := advance_kept (.refl s) _ _ _ rfl
  have k71 : Kept s t71 := advance_kept k70 _ _ _ rfl
  have k72 : Kept s t72 := advance_kept k71 _ _ _ rfl
  have k73 : Kept s t73 := advance_kept k72 _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have r69 : BodyReplay base stop s [mark base 69] t70 := by
    have run := upper_register (region _ (.refl s) rfl) 69 pc
      2 (.Regidx 17) rfl
    rw [registerStep,fallPC,pc_add _ 69 70 _ rfl] at run
    exact run
  have r70 : BodyReplay base stop t70 [mark base 70] t71 := by
    have h17 : t70.regs.get? .x17 = some 8192 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_register_immediate (region _ k70 rfl) 70 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) (1216) 8192 rfl h17
    rw [registerStep,fallPC,pc_add _ 70 71 _ rfl] at run
    exact run
  have r71 : BodyReplay base stop t71 [mark base 71] t72 := by
    have h11 : t71.regs.get? .x11 = some v11 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg11))
    have h17 : t71.regs.get? .x17 = some 9408 :=
      (advance_here _ _ _ _ (by decide))
    have run := add_registers (region _ k71 rfl) 71 (read_put _ _ _)
      (.Regidx 17) (.Regidx 11) (.Regidx 11) v11 9408 rfl h11 h17
    rw [registerStep,fallPC,pc_add _ 71 72 _ rfl] at run
    exact run
  have r72 : BodyReplay base stop t72 [mark base 72] t73 := by
    have h11 : t72.regs.get? .x11 = some (v11 + 9408) :=
      (advance_here _ _ _ _ (by decide))
    have h26 : t72.regs.get? .x26 = some v26 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg26)))
    have run := add_registers (region _ k72 rfl) 72 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) (.Regidx 11) (v11 + 9408) v26 rfl h11 h26
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have h18 : t73.regs.get? .x18 = some v18 :=
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg18))))
    have run := move_register (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) v18 rfl h18
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  exact ⟨r69.append (r70.append (r71.append (r72.append (r73)))),k74⟩

def handlerArgsTrace (base : Address) := [mark base 75]

def handlerArgsState (base v26 : Address) (s : Machine) :=
  let t76 := advanceData s (sitePC base 76) .x10 v26
  t76

theorem handlerArgs_run {p : Placement} {s : Machine} {base stop v26 : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 75))
    (arg26 : s.regs.get? .x26 = some v26) :
    BodyReplay base stop s (handlerArgsTrace base) (handlerArgsState base v26 s) ∧ Kept s (handlerArgsState base v26 s) := by
  let t76 := advanceData s (sitePC base 76) .x10 v26
  have k76 : Kept s t76 := advance_kept (.refl s) _ _ _ rfl
  have r75 : BodyReplay base stop s [mark base 75] t76 := by
    have h26 : s.regs.get? .x26 = some v26 :=
      arg26
    have run := move_register (region _ (.refl s) rfl) 75 pc
      (.Regidx 26) (.Regidx 10) v26 rfl h26
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  exact ⟨r75,k76⟩

end Discv5.HandleMessage.RISCV64
