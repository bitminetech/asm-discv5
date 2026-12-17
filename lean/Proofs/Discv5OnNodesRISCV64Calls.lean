import Proofs.Discv5OnNodesRISCV64Jumps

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

def msg_field_2Call (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 26) .x10 v26
  let u := advanceData t (sitePC base 27) .x11 2
  called u (childPC base .msg_field) (sitePC base 28)

def msg_field_2Events (base : Address) : List Access :=
  [mark base 25,mark base 26,mark base 27]

theorem msg_field_2_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (msg_field_2Events base) (msg_field_2Call s base v26) ∧
      Kept s (msg_field_2Call s base v26) := by
  let t := advanceData s (sitePC base 26) .x10 v26
  let u := advanceData t (sitePC base 27) .x11 2
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 25] t := by
    have run := move_register (region _ (.refl s) rfl) 25 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 26] u := by
    have run := add_register_immediate (region _ kt rfl) 26 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 27] (msg_field_2Call s base v26) :=
    msg_field_jump_2 (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def load_beCall (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 34) .x10 (v26 + 64#64)
  let u := advanceData t (sitePC base 35) .x11 8
  called u (childPC base .load_be) (sitePC base 36)

def load_beEvents (base : Address) : List Access :=
  [mark base 33,mark base 34,mark base 35]

theorem load_be_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .load_be) 0 = 0#1) :
    BodyReplay base stop s (load_beEvents base) (load_beCall s base v26) ∧
      Kept s (load_beCall s base v26) := by
  let t := advanceData s (sitePC base 34) .x10 (v26 + 64#64)
  let u := advanceData t (sitePC base 35) .x11 8
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 33] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 33 pc
      (.Regidx 26) (.Regidx 10) 64 v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 34] u := by
    have run := add_register_immediate (region _ kt rfl) 34 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 8 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 35] (load_beCall s base v26) :=
    load_be_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_matchCall (s : Machine) (base v10 v26 : Address) :=
  let t := advanceData s (sitePC base 37) .x12 v10
  let u := advanceData t (sitePC base 38) .x10 v26
  let v := advanceData u (sitePC base 39) .x11 (v26 + 176#64)
  let w := advanceData v (sitePC base 40) .x13 3
  called w (childPC base .request_match) (sitePC base 41)

def request_matchEvents (base : Address) : List Access :=
  [mark base 36,mark base 37,mark base 38,mark base 39,mark base 40]

theorem request_match_call {v10 v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .request_match) 0 = 0#1) :
    BodyReplay base stop s (request_matchEvents base) (request_matchCall s base v10 v26) ∧
      Kept s (request_matchCall s base v10 v26) := by
  let t := advanceData s (sitePC base 37) .x12 v10
  let u := advanceData t (sitePC base 38) .x10 v26
  let v := advanceData u (sitePC base 39) .x11 (v26 + 176#64)
  let w := advanceData v (sitePC base 40) .x13 3
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 36] t := by
    have run := move_register (region _ (.refl s) rfl) 36 pc
      (.Regidx 10) (.Regidx 12) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 37] u := by
    have run := move_register (region _ kt rfl) 37 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x26 = some v26 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 38] v := by
    have run := add_register_immediate (region _ ku rfl) 38 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) 176 v26 rfl h2
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 39] w := by
    have run := add_register_immediate (region _ kv rfl) 39 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 3 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have jump : BodyReplay base stop w [mark base 40] (request_matchCall s base v10 v26) :=
    request_match_jump (fun m h hm => region m (kw.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (jump)))),kept_put (kept_put (kept_put kw .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nodes_recordCall (s : Machine) (base v26 v22 v9 v21 : Address) :=
  let t := advanceData s (sitePC base 74) .x10 v26
  let u := advanceData t (sitePC base 75) .x11 v22
  let v := advanceData u (sitePC base 76) .x12 v9
  let w := advanceData v (sitePC base 77) .x13 v21
  let cleared1 := advanceData w (sitePC base 78) .x5 0
  let cleared2 := advanceData cleared1 (sitePC base 79) .x6 0
  let cleared3 := advanceData cleared2 (sitePC base 80) .x7 0
  let cleared4 := advanceData cleared3 (sitePC base 81) .x28 0
  let cleared5 := advanceData cleared4 (sitePC base 82) .x29 0
  let cleared6 := advanceData cleared5 (sitePC base 83) .x30 0
  let cleared7 := advanceData cleared6 (sitePC base 84) .x31 0
  let cleared8 := advanceData cleared7 (sitePC base 85) .x14 0
  let cleared9 := advanceData cleared8 (sitePC base 86) .x15 0
  let cleared10 := advanceData cleared9 (sitePC base 87) .x16 0
  let cleared11 := advanceData cleared10 (sitePC base 88) .x17 0
  let cleared12 := advanceData cleared11 (sitePC base 89) .x8 0
  let cleared13 := advanceData cleared12 (sitePC base 90) .x24 0
  let cleared14 := advanceData cleared13 (sitePC base 91) .x25 0
  let cleared15 := advanceData cleared14 (sitePC base 92) .x27 0
  called cleared15 (childPC base .nodes_record) (sitePC base 93)

def nodes_recordEvents (base : Address) : List Access :=
  [mark base 73,mark base 74,mark base 75,mark base 76,mark base 77,mark base 78,mark base 79,mark base 80,mark base 81,mark base 82,mark base 83,mark base 84,mark base 85,mark base 86,mark base 87,mark base 88,mark base 89,mark base 90,mark base 91,mark base 92]

theorem nodes_record_call {v26 v22 v9 v21 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 73))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v22 : s.regs.get? .x22 = some v22)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (arg_v21 : s.regs.get? .x21 = some v21)
    (aligned : Sail.BitVec.access (childPC base .nodes_record) 0 = 0#1) :
    BodyReplay base stop s (nodes_recordEvents base) (nodes_recordCall s base v26 v22 v9 v21) ∧
      Kept s (nodes_recordCall s base v26 v22 v9 v21) := by
  let t := advanceData s (sitePC base 74) .x10 v26
  let u := advanceData t (sitePC base 75) .x11 v22
  let v := advanceData u (sitePC base 76) .x12 v9
  let w := advanceData v (sitePC base 77) .x13 v21
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 73] t := by
    have run := move_register (region _ (.refl s) rfl) 73 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x22 = some v22 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v22
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 74] u := by
    have run := move_register (region _ kt rfl) 74 (read_put _ _ _)
      (.Regidx 22) (.Regidx 11) v22 rfl h1
    rw [registerStep,fallPC,pc_add _ 74 75 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x9 = some v9 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 75] v := by
    have run := move_register (region _ ku rfl) 75 (read_put _ _ _)
      (.Regidx 9) (.Regidx 12) v9 rfl h2
    rw [registerStep,fallPC,pc_add _ 75 76 _ rfl] at run
    exact run
  have h3 : v.regs.get? .x21 = some v21 := by
    unfold v u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v21
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 76] w := by
    have run := move_register (region _ kv rfl) 76 (read_put _ _ _)
      (.Regidx 21) (.Regidx 13) v21 rfl h3
    rw [registerStep,fallPC,pc_add _ 76 77 _ rfl] at run
    exact run
  let cleared1 := advanceData w (sitePC base 78) .x5 0
  let cleared2 := advanceData cleared1 (sitePC base 79) .x6 0
  let cleared3 := advanceData cleared2 (sitePC base 80) .x7 0
  let cleared4 := advanceData cleared3 (sitePC base 81) .x28 0
  let cleared5 := advanceData cleared4 (sitePC base 82) .x29 0
  let cleared6 := advanceData cleared5 (sitePC base 83) .x30 0
  let cleared7 := advanceData cleared6 (sitePC base 84) .x31 0
  let cleared8 := advanceData cleared7 (sitePC base 85) .x14 0
  let cleared9 := advanceData cleared8 (sitePC base 86) .x15 0
  let cleared10 := advanceData cleared9 (sitePC base 87) .x16 0
  let cleared11 := advanceData cleared10 (sitePC base 88) .x17 0
  let cleared12 := advanceData cleared11 (sitePC base 89) .x8 0
  let cleared13 := advanceData cleared12 (sitePC base 90) .x24 0
  let cleared14 := advanceData cleared13 (sitePC base 91) .x25 0
  let cleared15 := advanceData cleared14 (sitePC base 92) .x27 0
  have kcleared1 : Kept s cleared1 := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 77] cleared1 := by
    have run := add_register_immediate (region _ kw rfl) 77 (read_put _ _ _)
      (.Regidx 0) (.Regidx 5) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  have kcleared2 : Kept s cleared2 := advance_kept kcleared1 _ _ _ rfl
  have r5 : BodyReplay base stop cleared1 [mark base 78] cleared2 := by
    have run := add_register_immediate (region _ kcleared1 rfl) 78 (read_put _ _ _)
      (.Regidx 0) (.Regidx 6) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have kcleared3 : Kept s cleared3 := advance_kept kcleared2 _ _ _ rfl
  have r6 : BodyReplay base stop cleared2 [mark base 79] cleared3 := by
    have run := add_register_immediate (region _ kcleared2 rfl) 79 (read_put _ _ _)
      (.Regidx 0) (.Regidx 7) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 79 80 _ rfl] at run
    exact run
  have kcleared4 : Kept s cleared4 := advance_kept kcleared3 _ _ _ rfl
  have r7 : BodyReplay base stop cleared3 [mark base 80] cleared4 := by
    have run := add_register_immediate (region _ kcleared3 rfl) 80 (read_put _ _ _)
      (.Regidx 0) (.Regidx 28) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 80 81 _ rfl] at run
    exact run
  have kcleared5 : Kept s cleared5 := advance_kept kcleared4 _ _ _ rfl
  have r8 : BodyReplay base stop cleared4 [mark base 81] cleared5 := by
    have run := add_register_immediate (region _ kcleared4 rfl) 81 (read_put _ _ _)
      (.Regidx 0) (.Regidx 29) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 81 82 _ rfl] at run
    exact run
  have kcleared6 : Kept s cleared6 := advance_kept kcleared5 _ _ _ rfl
  have r9 : BodyReplay base stop cleared5 [mark base 82] cleared6 := by
    have run := add_register_immediate (region _ kcleared5 rfl) 82 (read_put _ _ _)
      (.Regidx 0) (.Regidx 30) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 82 83 _ rfl] at run
    exact run
  have kcleared7 : Kept s cleared7 := advance_kept kcleared6 _ _ _ rfl
  have r10 : BodyReplay base stop cleared6 [mark base 83] cleared7 := by
    have run := add_register_immediate (region _ kcleared6 rfl) 83 (read_put _ _ _)
      (.Regidx 0) (.Regidx 31) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 83 84 _ rfl] at run
    exact run
  have kcleared8 : Kept s cleared8 := advance_kept kcleared7 _ _ _ rfl
  have r11 : BodyReplay base stop cleared7 [mark base 84] cleared8 := by
    have run := add_register_immediate (region _ kcleared7 rfl) 84 (read_put _ _ _)
      (.Regidx 0) (.Regidx 14) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have kcleared9 : Kept s cleared9 := advance_kept kcleared8 _ _ _ rfl
  have r12 : BodyReplay base stop cleared8 [mark base 85] cleared9 := by
    have run := add_register_immediate (region _ kcleared8 rfl) 85 (read_put _ _ _)
      (.Regidx 0) (.Regidx 15) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 85 86 _ rfl] at run
    exact run
  have kcleared10 : Kept s cleared10 := advance_kept kcleared9 _ _ _ rfl
  have r13 : BodyReplay base stop cleared9 [mark base 86] cleared10 := by
    have run := add_register_immediate (region _ kcleared9 rfl) 86 (read_put _ _ _)
      (.Regidx 0) (.Regidx 16) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 86 87 _ rfl] at run
    exact run
  have kcleared11 : Kept s cleared11 := advance_kept kcleared10 _ _ _ rfl
  have r14 : BodyReplay base stop cleared10 [mark base 87] cleared11 := by
    have run := add_register_immediate (region _ kcleared10 rfl) 87 (read_put _ _ _)
      (.Regidx 0) (.Regidx 17) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 87 88 _ rfl] at run
    exact run
  have kcleared12 : Kept s cleared12 := advance_kept kcleared11 _ _ _ rfl
  have r15 : BodyReplay base stop cleared11 [mark base 88] cleared12 := by
    have run := add_register_immediate (region _ kcleared11 rfl) 88 (read_put _ _ _)
      (.Regidx 0) (.Regidx 8) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  have kcleared13 : Kept s cleared13 := advance_kept kcleared12 _ _ _ rfl
  have r16 : BodyReplay base stop cleared12 [mark base 89] cleared13 := by
    have run := add_register_immediate (region _ kcleared12 rfl) 89 (read_put _ _ _)
      (.Regidx 0) (.Regidx 24) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 89 90 _ rfl] at run
    exact run
  have kcleared14 : Kept s cleared14 := advance_kept kcleared13 _ _ _ rfl
  have r17 : BodyReplay base stop cleared13 [mark base 90] cleared14 := by
    have run := add_register_immediate (region _ kcleared13 rfl) 90 (read_put _ _ _)
      (.Regidx 0) (.Regidx 25) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 90 91 _ rfl] at run
    exact run
  have kcleared15 : Kept s cleared15 := advance_kept kcleared14 _ _ _ rfl
  have r18 : BodyReplay base stop cleared14 [mark base 91] cleared15 := by
    have run := add_register_immediate (region _ kcleared14 rfl) 91 (read_put _ _ _)
      (.Regidx 0) (.Regidx 27) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 91 92 _ rfl] at run
    exact run
  have jump : BodyReplay base stop cleared15 [mark base 92] (nodes_recordCall s base v26 v22 v9 v21) :=
    nodes_record_jump (fun m h hm => region m (kcleared15.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append (jump))))))))))))))))))),kept_put (kept_put (kept_put kcleared15 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_endCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 107) .x10 v26
  let u := advanceData t (sitePC base 108) .x11 v9
  let v := advanceData u (sitePC base 109) .x12 1
  called v (childPC base .request_end) (sitePC base 110)

def request_endEvents (base : Address) : List Access :=
  [mark base 106,mark base 107,mark base 108,mark base 109]

theorem request_end_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 106))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s (request_endEvents base) (request_endCall s base v26 v9) ∧
      Kept s (request_endCall s base v26 v9) := by
  let t := advanceData s (sitePC base 107) .x10 v26
  let u := advanceData t (sitePC base 108) .x11 v9
  let v := advanceData u (sitePC base 109) .x12 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 106] t := by
    have run := move_register (region _ (.refl s) rfl) 106 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 106 107 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 107] u := by
    have run := move_register (region _ kt rfl) 107 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 107 108 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 108] v := by
    have run := add_register_immediate (region _ ku rfl) 108 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 108 109 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 109] (request_endCall s base v26 v9) :=
    request_end_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnNodes.RISCV64
