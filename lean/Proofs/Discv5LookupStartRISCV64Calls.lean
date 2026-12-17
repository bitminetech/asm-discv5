import Proofs.Discv5LookupStartRISCV64Jumps

namespace Discv5.LookupStart.RISCV64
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

def emit_doneCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 27) .x10 v26
  let u := advanceData t (sitePC base 28) .x11 v9
  let v := advanceData u (sitePC base 29) .x12 0
  called v (childPC base .emit_done) (sitePC base 30)

def emit_doneEvents (base : Address) : List Access :=
  [mark base 26,mark base 27,mark base 28,mark base 29]

theorem emit_done_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 26))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .emit_done) 0 = 0#1) :
    BodyReplay base stop s (emit_doneEvents base) (emit_doneCall s base v26 v9) ∧
      Kept s (emit_doneCall s base v26 v9) := by
  let t := advanceData s (sitePC base 27) .x10 v26
  let u := advanceData t (sitePC base 28) .x11 v9
  let v := advanceData u (sitePC base 29) .x12 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 26] t := by
    have run := move_register (region _ (.refl s) rfl) 26 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 27] u := by
    have run := move_register (region _ kt rfl) 27 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 28] v := by
    have run := add_register_immediate (region _ ku rfl) 28 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 29] (emit_doneCall s base v26 v9) :=
    emit_done_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def zeroCall (s : Machine) (base v18 : Address) :=
  let t := advanceData s (sitePC base 32) .x10 v18
  let u := advanceData t (sitePC base 33) .x11 1848
  called u (childPC base .zero) (sitePC base 34)

def zeroEvents (base : Address) : List Access :=
  [mark base 31,mark base 32,mark base 33]

theorem zero_call {v18 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31))
    (arg_v18 : s.regs.get? .x18 = some v18)
    (aligned : Sail.BitVec.access (childPC base .zero) 0 = 0#1) :
    BodyReplay base stop s (zeroEvents base) (zeroCall s base v18) ∧
      Kept s (zeroCall s base v18) := by
  let t := advanceData s (sitePC base 32) .x10 v18
  let u := advanceData t (sitePC base 33) .x11 1848
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 31] t := by
    have run := move_register (region _ (.refl s) rfl) 31 pc
      (.Regidx 18) (.Regidx 10) v18 rfl arg_v18
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 32] u := by
    have run := add_register_immediate (region _ kt rfl) 32 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 1848 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 33] (zeroCall s base v18) :=
    zero_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def copyCall (s : Machine) (base v18 v9 : Address) :=
  let t := advanceData s (sitePC base 35) .x10 v18
  let u := advanceData t (sitePC base 36) .x11 v9
  let v := advanceData u (sitePC base 37) .x12 32
  called v (childPC base .copy) (sitePC base 38)

def copyEvents (base : Address) : List Access :=
  [mark base 34,mark base 35,mark base 36,mark base 37]

theorem copy_call {v18 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg_v18 : s.regs.get? .x18 = some v18)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (copyEvents base) (copyCall s base v18 v9) ∧
      Kept s (copyCall s base v18 v9) := by
  let t := advanceData s (sitePC base 35) .x10 v18
  let u := advanceData t (sitePC base 36) .x11 v9
  let v := advanceData u (sitePC base 37) .x12 32
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 34] t := by
    have run := move_register (region _ (.refl s) rfl) 34 pc
      (.Regidx 18) (.Regidx 10) v18 rfl arg_v18
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 35] u := by
    have run := move_register (region _ kt rfl) 35 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 36] v := by
    have run := add_register_immediate (region _ ku rfl) 36 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 37] (copyCall s base v18 v9) :=
    copy_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def candidate_insertCall (s : Machine) (base v26 v18 v20 : Address) :=
  let t := advanceData s (sitePC base 49) .x10 v26
  let u := advanceData t (sitePC base 50) .x11 v18
  let v := advanceData u (sitePC base 51) .x12 v20
  called v (childPC base .candidate_insert) (sitePC base 52)

def candidate_insertEvents (base : Address) : List Access :=
  [mark base 48,mark base 49,mark base 50,mark base 51]

theorem candidate_insert_call {v26 v18 v20 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 48))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v18 : s.regs.get? .x18 = some v18)
    (arg_v20 : s.regs.get? .x20 = some v20)
    (aligned : Sail.BitVec.access (childPC base .candidate_insert) 0 = 0#1) :
    BodyReplay base stop s (candidate_insertEvents base) (candidate_insertCall s base v26 v18 v20) ∧
      Kept s (candidate_insertCall s base v26 v18 v20) := by
  let t := advanceData s (sitePC base 49) .x10 v26
  let u := advanceData t (sitePC base 50) .x11 v18
  let v := advanceData u (sitePC base 51) .x12 v20
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 48] t := by
    have run := move_register (region _ (.refl s) rfl) 48 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 48 49 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some v18 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v18
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 49] u := by
    have run := move_register (region _ kt rfl) 49 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) v18 rfl h1
    rw [registerStep,fallPC,pc_add _ 49 50 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x20 = some v20 := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v20
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 50] v := by
    have run := move_register (region _ ku rfl) 50 (read_put _ _ _)
      (.Regidx 20) (.Regidx 12) v20 rfl h2
    rw [registerStep,fallPC,pc_add _ 50 51 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 51] (candidate_insertCall s base v26 v18 v20) :=
    candidate_insert_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (jump))),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def lookup_advanceCall (s : Machine) (base v26 v18 : Address) :=
  let t := advanceData s (sitePC base 56) .x10 v26
  let u := advanceData t (sitePC base 57) .x11 v18
  called u (childPC base .lookup_advance) (sitePC base 58)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 55,mark base 56,mark base 57]

theorem lookup_advance_call {v26 v18 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 55))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v18 : s.regs.get? .x18 = some v18)
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s (lookup_advanceEvents base) (lookup_advanceCall s base v26 v18) ∧
      Kept s (lookup_advanceCall s base v26 v18) := by
  let t := advanceData s (sitePC base 56) .x10 v26
  let u := advanceData t (sitePC base 57) .x11 v18
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 55] t := by
    have run := move_register (region _ (.refl s) rfl) 55 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some v18 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v18
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 56] u := by
    have run := move_register (region _ kt rfl) 56 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) v18 rfl h1
    rw [registerStep,fallPC,pc_add _ 56 57 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 57] (lookup_advanceCall s base v26 v18) :=
    lookup_advance_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.LookupStart.RISCV64
