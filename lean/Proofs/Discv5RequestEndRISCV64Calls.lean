import Proofs.Discv5RequestEndRISCV64Jumps

namespace Discv5.RequestEnd.RISCV64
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

def node_findCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 22) .x10 v26
  let u := advanceData t (sitePC base 23) .x11 v9
  called u (childPC base .node_find) (sitePC base 24)

def node_findEvents (base : Address) : List Access :=
  [mark base 21,mark base 22,mark base 23]

theorem node_find_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .node_find) 0 = 0#1) :
    BodyReplay base stop s (node_findEvents base) (node_findCall s base v26 v9) ∧
      Kept s (node_findCall s base v26 v9) := by
  let t := advanceData s (sitePC base 22) .x10 v26
  let u := advanceData t (sitePC base 23) .x11 v9
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 21] t := by
    have run := move_register (region _ (.refl s) rfl) 21 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 22] u := by
    have run := move_register (region _ kt rfl) 22 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 23] (node_findCall s base v26 v9) :=
    node_find_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def node_removeCall (s : Machine) (base v26 v20 : Address) :=
  let t := advanceData s (sitePC base 42) .x10 v26
  let u := advanceData t (sitePC base 43) .x11 v20
  called u (childPC base .node_remove) (sitePC base 44)

def node_removeEvents (base : Address) : List Access :=
  [mark base 41,mark base 42,mark base 43]

theorem node_remove_call {v26 v20 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v20 : s.regs.get? .x20 = some v20)
    (aligned : Sail.BitVec.access (childPC base .node_remove) 0 = 0#1) :
    BodyReplay base stop s (node_removeEvents base) (node_removeCall s base v26 v20) ∧
      Kept s (node_removeCall s base v26 v20) := by
  let t := advanceData s (sitePC base 42) .x10 v26
  let u := advanceData t (sitePC base 43) .x11 v20
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 41] t := by
    have run := move_register (region _ (.refl s) rfl) 41 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x20 = some v20 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v20
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 42] u := by
    have run := move_register (region _ kt rfl) 42 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h1
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 43] (node_removeCall s base v26 v20) :=
    node_remove_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def candidate_findCall (s : Machine) (base v20 v9 : Address) :=
  let t := advanceData s (sitePC base 58) .x10 v20
  let u := advanceData t (sitePC base 59) .x11 v9
  called u (childPC base .candidate_find) (sitePC base 60)

def candidate_findEvents (base : Address) : List Access :=
  [mark base 57,mark base 58,mark base 59]

theorem candidate_find_call {v20 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (arg_v20 : s.regs.get? .x20 = some v20)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .candidate_find) 0 = 0#1) :
    BodyReplay base stop s (candidate_findEvents base) (candidate_findCall s base v20 v9) ∧
      Kept s (candidate_findCall s base v20 v9) := by
  let t := advanceData s (sitePC base 58) .x10 v20
  let u := advanceData t (sitePC base 59) .x11 v9
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 57] t := by
    have run := move_register (region _ (.refl s) rfl) 57 pc
      (.Regidx 20) (.Regidx 10) v20 rfl arg_v20
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 58] u := by
    have run := move_register (region _ kt rfl) 58 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 59] (candidate_findCall s base v20 v9) :=
    candidate_find_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def lookup_advanceCall (s : Machine) (base v26 v20 : Address) :=
  let t := advanceData s (sitePC base 66) .x10 v26
  let u := advanceData t (sitePC base 67) .x11 v20
  called u (childPC base .lookup_advance) (sitePC base 68)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 65,mark base 66,mark base 67]

theorem lookup_advance_call {v26 v20 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v20 : s.regs.get? .x20 = some v20)
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s (lookup_advanceEvents base) (lookup_advanceCall s base v26 v20) ∧
      Kept s (lookup_advanceCall s base v26 v20) := by
  let t := advanceData s (sitePC base 66) .x10 v26
  let u := advanceData t (sitePC base 67) .x11 v20
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 65] t := by
    have run := move_register (region _ (.refl s) rfl) 65 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x20 = some v20 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v20
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 66] u := by
    have run := move_register (region _ kt rfl) 66 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h1
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 67] (lookup_advanceCall s base v26 v20) :=
    lookup_advance_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.RequestEnd.RISCV64
