import Proofs.Discv5TimersRISCV64Jumps

namespace Discv5.Timers.RISCV64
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

def request_endCall (s : Machine) (base v26 v18 : Address) :=
  let t := advanceData s (sitePC base 28) .x10 v26
  let u := advanceData t (sitePC base 29) .x11 v18
  called u (childPC base .request_end) (sitePC base 30)

def request_endEvents (base : Address) : List Access :=
  [mark base 27,mark base 28,mark base 29]

theorem request_end_call {v26 v18 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v18 : s.regs.get? .x18 = some v18)
    (aligned : Sail.BitVec.access (childPC base .request_end) 0 = 0#1) :
    BodyReplay base stop s (request_endEvents base) (request_endCall s base v26 v18) ∧
      Kept s (request_endCall s base v26 v18) := by
  let t := advanceData s (sitePC base 28) .x10 v26
  let u := advanceData t (sitePC base 29) .x11 v18
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 27] t := by
    have run := move_register (region _ (.refl s) rfl) 27 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some v18 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v18
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 28] u := by
    have run := move_register (region _ kt rfl) 28 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) v18 rfl h1
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 29] (request_endCall s base v26 v18) :=
    request_end_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_startCall (s : Machine) (base v26 v21 : Address) :=
  let t := advanceData s (sitePC base 58) .x10 v26
  let u := advanceData t (sitePC base 59) .x11 v21
  let v := advanceData u (sitePC base 60) .x12 513
  let w := advanceData v (sitePC base 61) .x13 0
  let y := advanceData w (sitePC base 62) .x14 0
  called y (childPC base .request_start) (sitePC base 63)

def request_startEvents (base : Address) : List Access :=
  [mark base 57,mark base 58,mark base 59,mark base 60,mark base 61,mark base 62]

theorem request_start_call {v26 v21 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v21 : s.regs.get? .x21 = some v21)
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s (request_startEvents base) (request_startCall s base v26 v21) ∧
      Kept s (request_startCall s base v26 v21) := by
  let t := advanceData s (sitePC base 58) .x10 v26
  let u := advanceData t (sitePC base 59) .x11 v21
  let v := advanceData u (sitePC base 60) .x12 513
  let w := advanceData v (sitePC base 61) .x13 0
  let y := advanceData w (sitePC base 62) .x14 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 57] t := by
    have run := move_register (region _ (.refl s) rfl) 57 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x21 = some v21 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v21
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 58] u := by
    have run := move_register (region _ kt rfl) 58 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) v21 rfl h1
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 59] v := by
    have run := add_register_immediate (region _ ku rfl) 59 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 513 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 60] w := by
    have run := add_register_immediate (region _ kv rfl) 60 (read_put _ _ _)
      (.Regidx 0) (.Regidx 13) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have ky : Kept s y := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 61] y := by
    have run := add_register_immediate (region _ kw rfl) 61 (read_put _ _ _)
      (.Regidx 0) (.Regidx 14) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 61 62 _ rfl] at run
    exact run
  have jump : BodyReplay base stop y [mark base 62] (request_startCall s base v26 v21) :=
    request_start_jump (fun m h hm => region m (ky.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (jump))))),kept_put (kept_put (kept_put ky .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def lookup_startCall (s : Machine) (base v26 v9 : Address) :=
  let t := advanceData s (sitePC base 78) .x10 v26
  let u := advanceData t (sitePC base 79) .x11 (v9 + 72#64)
  called u (childPC base .lookup_start) (sitePC base 80)

def lookup_startEvents (base : Address) : List Access :=
  [mark base 77,mark base 78,mark base 79]

theorem lookup_start_call {v26 v9 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 77))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (aligned : Sail.BitVec.access (childPC base .lookup_start) 0 = 0#1) :
    BodyReplay base stop s (lookup_startEvents base) (lookup_startCall s base v26 v9) ∧
      Kept s (lookup_startCall s base v26 v9) := by
  let t := advanceData s (sitePC base 78) .x10 v26
  let u := advanceData t (sitePC base 79) .x11 (v9 + 72#64)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 77] t := by
    have run := move_register (region _ (.refl s) rfl) 77 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 77 78 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 78] u := by
    have run := add_register_immediate (region _ kt rfl) 78 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 72 v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 78 79 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 79] (lookup_startCall s base v26 v9) :=
    lookup_start_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def lookup_advanceCall (s : Machine) (base v26 v18 : Address) :=
  let t := advanceData s (sitePC base 85) .x10 v26
  let u := advanceData t (sitePC base 86) .x11 v18
  called u (childPC base .lookup_advance) (sitePC base 87)

def lookup_advanceEvents (base : Address) : List Access :=
  [mark base 84,mark base 85,mark base 86]

theorem lookup_advance_call {v26 v18 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 84))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v18 : s.regs.get? .x18 = some v18)
    (aligned : Sail.BitVec.access (childPC base .lookup_advance) 0 = 0#1) :
    BodyReplay base stop s (lookup_advanceEvents base) (lookup_advanceCall s base v26 v18) ∧
      Kept s (lookup_advanceCall s base v26 v18) := by
  let t := advanceData s (sitePC base 85) .x10 v26
  let u := advanceData t (sitePC base 86) .x11 v18
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 84] t := by
    have run := move_register (region _ (.refl s) rfl) 84 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 84 85 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some v18 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v18
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 85] u := by
    have run := move_register (region _ kt rfl) 85 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) v18 rfl h1
    rw [registerStep,fallPC,pc_add _ 85 86 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 86] (lookup_advanceCall s base v26 v18) :=
    lookup_advance_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.Timers.RISCV64
