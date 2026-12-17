import Proofs.Discv5OnPongRISCV64Jumps

namespace Discv5.OnPong.RISCV64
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

variable {p : Placement} {s : Machine} {base stop : Address}

def msg_fieldCall (s : Machine) (base : Address) :=
  let t := advanceData s (sitePC base 19) .x11 1
  called t (childPC base .msg_field) (sitePC base 20)

def msg_fieldEvents (base : Address) : List Access :=
  [mark base 18,mark base 19]

theorem msg_field_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 18))
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (msg_fieldEvents base) (msg_fieldCall s base) ∧
      Kept s (msg_fieldCall s base) := by
  let t := advanceData s (sitePC base 19) .x11 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 18] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 18 pc
      (.Regidx 0) (.Regidx 11) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 19] (msg_fieldCall s base) :=
    msg_field_jump (fun m h hm => region m (kt.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (jump),kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def item_uintCall (s : Machine) (base v10 v26 : Address) :=
  let t := advanceData s (sitePC base 21) .x11 v10
  let u := advanceData t (sitePC base 22) .x10 v26
  called u (childPC base .item_uint) (sitePC base 23)

def item_uintEvents (base : Address) : List Access :=
  [mark base 20,mark base 21,mark base 22]

theorem item_uint_call {v10 v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s (item_uintEvents base) (item_uintCall s base v10 v26) ∧
      Kept s (item_uintCall s base v10 v26) := by
  let t := advanceData s (sitePC base 21) .x11 v10
  let u := advanceData t (sitePC base 22) .x10 v26
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 20] t := by
    have run := move_register (region _ (.refl s) rfl) 20 pc
      (.Regidx 10) (.Regidx 11) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 21] u := by
    have run := move_register (region _ kt rfl) 21 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 22] (item_uintCall s base v10 v26) :=
    item_uint_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def load_beCall (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 26) .x10 (v26 + 64#64)
  let u := advanceData t (sitePC base 27) .x11 8
  called u (childPC base .load_be) (sitePC base 28)

def load_beEvents (base : Address) : List Access :=
  [mark base 25,mark base 26,mark base 27]

theorem load_be_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .load_be) 0 = 0#1) :
    BodyReplay base stop s (load_beEvents base) (load_beCall s base v26) ∧
      Kept s (load_beCall s base v26) := by
  let t := advanceData s (sitePC base 26) .x10 (v26 + 64#64)
  let u := advanceData t (sitePC base 27) .x11 8
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 25] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 25 pc
      (.Regidx 26) (.Regidx 10) 64 v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 26] u := by
    have run := add_register_immediate (region _ kt rfl) 26 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 8 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 27] (load_beCall s base v26) :=
    load_be_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_matchCall (s : Machine) (base v10 v26 : Address) :=
  let t := advanceData s (sitePC base 29) .x12 v10
  let u := advanceData t (sitePC base 30) .x10 v26
  let v := advanceData u (sitePC base 31) .x11 (v26 + 176#64)
  let w := advanceData v (sitePC base 32) .x13 1
  called w (childPC base .request_match) (sitePC base 33)

def request_matchEvents (base : Address) : List Access :=
  [mark base 28,mark base 29,mark base 30,mark base 31,mark base 32]

theorem request_match_call {v10 v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .request_match) 0 = 0#1) :
    BodyReplay base stop s (request_matchEvents base) (request_matchCall s base v10 v26) ∧
      Kept s (request_matchCall s base v10 v26) := by
  let t := advanceData s (sitePC base 29) .x12 v10
  let u := advanceData t (sitePC base 30) .x10 v26
  let v := advanceData u (sitePC base 31) .x11 (v26 + 176#64)
  let w := advanceData v (sitePC base 32) .x13 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 28] t := by
    have run := move_register (region _ (.refl s) rfl) 28 pc
      (.Regidx 10) (.Regidx 12) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 29] u := by
    have run := move_register (region _ kt rfl) 29 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x26 = some v26 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 30] v := by
    have run := add_register_immediate (region _ ku rfl) 30 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) 176 v26 rfl h2
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 31] w := by
    have run := add_register_immediate (region _ kv rfl) 31 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  have jump : BodyReplay base stop w [mark base 32] (request_matchCall s base v10 v26) :=
    request_match_jump (fun m h hm => region m (kw.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (jump)))),kept_put (kept_put (kept_put kw .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def msg_field_4Call (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 36) .x10 v26
  let u := advanceData t (sitePC base 37) .x11 2
  called u (childPC base .msg_field) (sitePC base 38)

def msg_field_4Events (base : Address) : List Access :=
  [mark base 35,mark base 36,mark base 37]

theorem msg_field_4_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (msg_field_4Events base) (msg_field_4Call s base v26) ∧
      Kept s (msg_field_4Call s base v26) := by
  let t := advanceData s (sitePC base 36) .x10 v26
  let u := advanceData t (sitePC base 37) .x11 2
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 35] t := by
    have run := move_register (region _ (.refl s) rfl) 35 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 36] u := by
    have run := add_register_immediate (region _ kt rfl) 36 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 37] (msg_field_4Call s base v26) :=
    msg_field_jump_4 (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def msg_field_5Call (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 49) .x10 v26
  let u := advanceData t (sitePC base 50) .x11 3
  called u (childPC base .msg_field) (sitePC base 51)

def msg_field_5Events (base : Address) : List Access :=
  [mark base 48,mark base 49,mark base 50]

theorem msg_field_5_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (msg_field_5Events base) (msg_field_5Call s base v26) ∧
      Kept s (msg_field_5Call s base v26) := by
  let t := advanceData s (sitePC base 49) .x10 v26
  let u := advanceData t (sitePC base 50) .x11 3
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 48] t := by
    have run := move_register (region _ (.refl s) rfl) 48 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 49] u := by
    have run := add_register_immediate (region _ kt rfl) 49 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 49 50 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 50] (msg_field_5Call s base v26) :=
    msg_field_jump_5 (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def item_uint_6Call (s : Machine) (base v10 v26 : Address) :=
  let t := advanceData s (sitePC base 52) .x11 v10
  let u := advanceData t (sitePC base 53) .x10 v26
  called u (childPC base .item_uint) (sitePC base 54)

def item_uint_6Events (base : Address) : List Access :=
  [mark base 51,mark base 52,mark base 53]

theorem item_uint_6_call {v10 v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s (item_uint_6Events base) (item_uint_6Call s base v10 v26) ∧
      Kept s (item_uint_6Call s base v10 v26) := by
  let t := advanceData s (sitePC base 52) .x11 v10
  let u := advanceData t (sitePC base 53) .x10 v26
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 51] t := by
    have run := move_register (region _ (.refl s) rfl) 51 pc
      (.Regidx 10) (.Regidx 11) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 52] u := by
    have run := move_register (region _ kt rfl) 52 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 53] (item_uint_6Call s base v10 v26) :=
    item_uint_jump_6 (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def actionCall (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 59) .x10 v26
  let u := advanceData t (sitePC base 60) .x11 4
  let v := advanceData u (sitePC base 61) .x12 80
  called v (childPC base .action) (sitePC base 62)

def actionEvents (base : Address) : List Access :=
  [mark base 58,mark base 59,mark base 60,mark base 61]

theorem action_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 58))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .action) 0 = 0#1) :
    BodyReplay base stop s (actionEvents base) (actionCall s base v26) ∧
      Kept s (actionCall s base v26) := by
  let t := advanceData s (sitePC base 59) .x10 v26
  let u := advanceData t (sitePC base 60) .x11 4
  let v := advanceData u (sitePC base 61) .x12 80
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 58] t := by
    have run := move_register (region _ (.refl s) rfl) 58 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 59] u := by
    have run := add_register_immediate (region _ kt rfl) 59 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 60] v := by
    have run := add_register_immediate (region _ ku rfl) 60 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 80 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 61] (actionCall s base v26) :=
    action_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def copyCall (s : Machine) (base v22 : Address) :=
  let t := advanceData s (sitePC base 77) .x12 v22
  called t (childPC base .copy) (sitePC base 78)

def copyEvents (base : Address) : List Access :=
  [mark base 76,mark base 77]

theorem copy_call {v22 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 76))
    (arg_v22 : s.regs.get? .x22 = some v22)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (copyEvents base) (copyCall s base v22) ∧
      Kept s (copyCall s base v22) := by
  let t := advanceData s (sitePC base 77) .x12 v22
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 76] t := by
    have run := move_register (region _ (.refl s) rfl) 76 pc
      (.Regidx 22) (.Regidx 12) v22 rfl arg_v22
    rw [registerStep,fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 77] (copyCall s base v22) :=
    copy_jump (fun m h hm => region m (kt.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (jump),kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def copy_9Call (s : Machine) (base v20 v26 : Address) :=
  let t := advanceData s (sitePC base 79) .x10 (v20 + 48#64)
  let u := advanceData t (sitePC base 80) .x11 (v26 + 176#64)
  let v := advanceData u (sitePC base 81) .x12 32
  called v (childPC base .copy) (sitePC base 82)

def copy_9Events (base : Address) : List Access :=
  [mark base 78,mark base 79,mark base 80,mark base 81]

theorem copy_9_call {v20 v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 78))
    (arg_v20 : s.regs.get? .x20 = some v20)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (copy_9Events base) (copy_9Call s base v20 v26) ∧
      Kept s (copy_9Call s base v20 v26) := by
  let t := advanceData s (sitePC base 79) .x10 (v20 + 48#64)
  let u := advanceData t (sitePC base 80) .x11 (v26 + 176#64)
  let v := advanceData u (sitePC base 81) .x12 32
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 78] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 78 pc
      (.Regidx 20) (.Regidx 10) 48 v20 rfl arg_v20
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 79] u := by
    have run := add_register_immediate (region _ kt rfl) 79 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) 176 v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 79 80 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 80] v := by
    have run := add_register_immediate (region _ ku rfl) 80 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 81] (copy_9Call s base v20 v26) :=
    copy_jump_9 (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_endCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 83) .x10 v26
  let u := advanceData t (sitePC base 84) .x11 v9
  let v := advanceData u (sitePC base 85) .x12 1
  called v (childPC base .request_end) (sitePC base 86)

def request_endEvents (base : Address) : List Access :=
  [mark base 82,mark base 83,mark base 84,mark base 85]

theorem request_end_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 82))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s (request_endEvents base) (request_endCall s base v26 v9) ∧
      Kept s (request_endCall s base v26 v9) := by
  let t := advanceData s (sitePC base 83) .x10 v26
  let u := advanceData t (sitePC base 84) .x11 v9
  let v := advanceData u (sitePC base 85) .x12 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 82] t := by
    have run := move_register (region _ (.refl s) rfl) 82 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 82 83 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 83] u := by
    have run := move_register (region _ kt rfl) 83 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 83 84 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 84] v := by
    have run := add_register_immediate (region _ ku rfl) 84 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 85] (request_endCall s base v26 v9) :=
    request_end_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def node_findCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 87) .x10 v26
  let u := advanceData t (sitePC base 88) .x11 v9
  called u (childPC base .node_find) (sitePC base 89)

def node_findEvents (base : Address) : List Access :=
  [mark base 86,mark base 87,mark base 88]

theorem node_find_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 86))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .node_find) 0 = 0#1) :
    BodyReplay base stop s (node_findEvents base) (node_findCall s base v26 v9) ∧
      Kept s (node_findCall s base v26 v9) := by
  let t := advanceData s (sitePC base 87) .x10 v26
  let u := advanceData t (sitePC base 88) .x11 v9
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 86] t := by
    have run := move_register (region _ (.refl s) rfl) 86 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 87] u := by
    have run := move_register (region _ kt rfl) 87 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 87 88 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 88] (node_findCall s base v26 v9) :=
    node_find_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_startCall (s : Machine) (base v26 v19 : Address) :=
  let t := advanceData s (sitePC base 94) .x10 v26
  let u := advanceData t (sitePC base 95) .x11 v19
  let v := advanceData u (sitePC base 96) .x12 771
  let w := advanceData v (sitePC base 97) .x13 1
  let y := advanceData w (sitePC base 98) .x14 0
  called y (childPC base .request_start) (sitePC base 99)

def request_startEvents (base : Address) : List Access :=
  [mark base 93,mark base 94,mark base 95,mark base 96,mark base 97,mark base 98]

theorem request_start_call {v26 v19 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 93))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v19 : s.regs.get? .x19 = some v19)
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s (request_startEvents base) (request_startCall s base v26 v19) ∧
      Kept s (request_startCall s base v26 v19) := by
  let t := advanceData s (sitePC base 94) .x10 v26
  let u := advanceData t (sitePC base 95) .x11 v19
  let v := advanceData u (sitePC base 96) .x12 771
  let w := advanceData v (sitePC base 97) .x13 1
  let y := advanceData w (sitePC base 98) .x14 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 93] t := by
    have run := move_register (region _ (.refl s) rfl) 93 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 93 94 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x19 = some v19 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v19
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 94] u := by
    have run := move_register (region _ kt rfl) 94 (read_put _ _ _)
      (.Regidx 19) (.Regidx 11) v19 rfl h1
    rw [registerStep,fallPC,pc_add _ 94 95 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 95] v := by
    have run := add_register_immediate (region _ ku rfl) 95 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 771 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 95 96 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 96] w := by
    have run := add_register_immediate (region _ kv rfl) 96 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 96 97 _ rfl] at run
    exact run
  have ky : Kept s y := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 97] y := by
    have run := add_register_immediate (region _ kw rfl) 97 (read_put _ _ _)
      (.Regidx 0) (.Regidx 14) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 97 98 _ rfl] at run
    exact run
  have jump : BodyReplay base stop y [mark base 98] (request_startCall s base v26 v19) :=
    request_start_jump (fun m h hm => region m (ky.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (jump))))),kept_put (kept_put (kept_put ky .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnPong.RISCV64
