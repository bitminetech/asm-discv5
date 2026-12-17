import Proofs.Discv5OnFindNodeRISCV64Jumps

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

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

variable {p : Placement} {s : Machine} {base stop : Address}

def msg_fieldCall (s : Machine) (base v10 : Address) :=
  let t := advanceData s (sitePC base 15) .x26 v10
  let u := advanceData t (sitePC base 16) .x11 1
  called u (childPC base .msg_field) (sitePC base 17)

def msg_fieldEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16]

theorem msg_field_call {v10 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (aligned : Sail.BitVec.access (childPC base .msg_field) 0 = 0#1) :
    BodyReplay base stop s (msg_fieldEvents base) (msg_fieldCall s base v10) ∧
      Kept s (msg_fieldCall s base v10) := by
  let t := advanceData s (sitePC base 15) .x26 v10
  let u := advanceData t (sitePC base 16) .x11 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 15] u := by
    have run := add_register_immediate (region _ kt rfl) 15 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 16] (msg_fieldCall s base v10) :=
    msg_field_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def item_uintCall (s : Machine) (base v26 : Address) :=
  let t := advanceData s (sitePC base 39) .x10 v26
  called t (childPC base .item_uint) (sitePC base 40)

def item_uintEvents (base : Address) : List Access :=
  [mark base 38,mark base 39]

theorem item_uint_call {v26 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (aligned : Sail.BitVec.access (childPC base .item_uint) 0 = 0#1) :
    BodyReplay base stop s (item_uintEvents base) (item_uintCall s base v26) ∧
      Kept s (item_uintCall s base v26) := by
  let t := advanceData s (sitePC base 39) .x10 v26
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 38] t := by
    have run := move_register (region _ (.refl s) rfl) 38 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 39] (item_uintCall s base v26) :=
    item_uint_jump (fun m h hm => region m (kt.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (jump),kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def log_distanceCall (s : Machine) (base v23 : Address) :=
  let t := advanceData s (sitePC base 98) .x11 v23
  called t (childPC base .log_distance) (sitePC base 99)

def log_distanceEvents (base : Address) : List Access :=
  [mark base 97,mark base 98]

theorem log_distance_call {v23 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 97))
    (arg_v23 : s.regs.get? .x23 = some v23)
    (aligned : Sail.BitVec.access (childPC base .log_distance) 0 = 0#1) :
    BodyReplay base stop s (log_distanceEvents base) (log_distanceCall s base v23) ∧
      Kept s (log_distanceCall s base v23) := by
  let t := advanceData s (sitePC base 98) .x11 v23
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 97] t := by
    have run := move_register (region _ (.refl s) rfl) 97 pc
      (.Regidx 23) (.Regidx 11) v23 rfl arg_v23
    rw [registerStep,fallPC,pc_add _ 97 98 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 98] (log_distanceCall s base v23) :=
    log_distance_jump (fun m h hm => region m (kt.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (jump),kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nodes_packCall (s : Machine) (base v26 v21 : Address) :=
  let t := advanceData s (sitePC base 112) .x10 v26
  let u := advanceData t (sitePC base 113) .x11 v21
  let v := advanceData u (sitePC base 114) .x12 0
  let w := advanceData v (sitePC base 115) .x13 0
  called w (childPC base .nodes_pack) (sitePC base 116)

def nodes_packEvents (base : Address) : List Access :=
  [mark base 111,mark base 112,mark base 113,mark base 114,mark base 115]

theorem nodes_pack_call {v26 v21 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 111))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v21 : s.regs.get? .x21 = some v21)
    (aligned : Sail.BitVec.access (childPC base .nodes_pack) 0 = 0#1) :
    BodyReplay base stop s (nodes_packEvents base) (nodes_packCall s base v26 v21) ∧
      Kept s (nodes_packCall s base v26 v21) := by
  let t := advanceData s (sitePC base 112) .x10 v26
  let u := advanceData t (sitePC base 113) .x11 v21
  let v := advanceData u (sitePC base 114) .x12 0
  let w := advanceData v (sitePC base 115) .x13 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 111] t := by
    have run := move_register (region _ (.refl s) rfl) 111 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 111 112 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x21 = some v21 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v21
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 112] u := by
    have run := move_register (region _ kt rfl) 112 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) v21 rfl h1
    rw [registerStep,fallPC,pc_add _ 112 113 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 113] v := by
    have run := add_register_immediate (region _ ku rfl) 113 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 113 114 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 114] w := by
    have run := add_register_immediate (region _ kv rfl) 114 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 114 115 _ rfl] at run
    exact run
  have jump : BodyReplay base stop w [mark base 115] (nodes_packCall s base v26 v21) :=
    nodes_pack_jump (fun m h hm => region m (kw.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (jump)))),kept_put (kept_put (kept_put kw .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nodes_pack_4Call (s : Machine) (base v10 v26 v21 : Address) :=
  let t := advanceData s (sitePC base 117) .x13 v10
  let u := advanceData t (sitePC base 118) .x10 v26
  let v := advanceData u (sitePC base 119) .x11 v21
  let w := advanceData v (sitePC base 120) .x12 1
  called w (childPC base .nodes_pack) (sitePC base 121)

def nodes_pack_4Events (base : Address) : List Access :=
  [mark base 116,mark base 117,mark base 118,mark base 119,mark base 120]

theorem nodes_pack_4_call {v10 v26 v21 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 116))
    (arg_v10 : s.regs.get? .x10 = some v10)
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v21 : s.regs.get? .x21 = some v21)
    (aligned : Sail.BitVec.access (childPC base .nodes_pack) 0 = 0#1) :
    BodyReplay base stop s (nodes_pack_4Events base) (nodes_pack_4Call s base v10 v26 v21) ∧
      Kept s (nodes_pack_4Call s base v10 v26 v21) := by
  let t := advanceData s (sitePC base 117) .x13 v10
  let u := advanceData t (sitePC base 118) .x10 v26
  let v := advanceData u (sitePC base 119) .x11 v21
  let w := advanceData v (sitePC base 120) .x12 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 116] t := by
    have run := move_register (region _ (.refl s) rfl) 116 pc
      (.Regidx 10) (.Regidx 13) v10 rfl arg_v10
    rw [registerStep,fallPC,pc_add _ 116 117 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some v26 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v26
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 117] u := by
    have run := move_register (region _ kt rfl) 117 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) v26 rfl h1
    rw [registerStep,fallPC,pc_add _ 117 118 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x21 = some v21 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v21
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 118] v := by
    have run := move_register (region _ ku rfl) 118 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) v21 rfl h2
    rw [registerStep,fallPC,pc_add _ 118 119 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 119] w := by
    have run := add_register_immediate (region _ kv rfl) 119 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 119 120 _ rfl] at run
    exact run
  have jump : BodyReplay base stop w [mark base 120] (nodes_pack_4Call s base v10 v26 v21) :=
    nodes_pack_jump_4 (fun m h hm => region m (kw.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (jump)))),kept_put (kept_put (kept_put kw .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnFindNode.RISCV64
