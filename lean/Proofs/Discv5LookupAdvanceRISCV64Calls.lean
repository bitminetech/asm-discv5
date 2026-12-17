import Proofs.Discv5LookupAdvanceRISCV64Jumps

namespace Discv5.LookupAdvance.RISCV64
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

def lookup_distancesCall (s : Machine) (base v9 v20 : Address) :=
  let t := advanceData s (sitePC base 52) .x10 v9
  let u := advanceData t (sitePC base 53) .x11 v20
  called u (childPC base .lookup_distances) (sitePC base 54)

def lookup_distancesEvents (base : Address) : List Access :=
  [mark base 51,mark base 52,mark base 53]

theorem lookup_distances_call {v9 v20 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 51))
    (arg_v9 : s.regs.get? .x9 = some v9)
    (arg_v20 : s.regs.get? .x20 = some v20)
    (aligned : Sail.BitVec.access (childPC base .lookup_distances) 0 = 0#1) :
    BodyReplay base stop s (lookup_distancesEvents base) (lookup_distancesCall s base v9 v20) ∧
      Kept s (lookup_distancesCall s base v9 v20) := by
  let t := advanceData s (sitePC base 52) .x10 v9
  let u := advanceData t (sitePC base 53) .x11 v20
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 51] t := by
    have run := move_register (region _ (.refl s) rfl) 51 pc
      (.Regidx 9) (.Regidx 10) v9 rfl arg_v9
    rw [registerStep,fallPC,pc_add _ 51 52 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x20 = some v20 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v20
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 52] u := by
    have run := move_register (region _ kt rfl) 52 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h1
    rw [registerStep,fallPC,pc_add _ 52 53 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 53] (lookup_distancesCall s base v9 v20) :=
    lookup_distances_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def request_startCall (s : Machine) (base v26 v20 : Address) :=
  let t := advanceData s (sitePC base 59) .x10 v26
  let u := advanceData t (sitePC base 60) .x11 v20
  called u (childPC base .request_start) (sitePC base 61)

def request_startEvents (base : Address) : List Access :=
  [mark base 58,mark base 59,mark base 60]

theorem request_start_call {v26 v20 : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 58))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v20 : s.regs.get? .x20 = some v20)
    (aligned : Sail.BitVec.access (childPC base .request_start) 0 = 0#1) :
    BodyReplay base stop s (request_startEvents base) (request_startCall s base v26 v20) ∧
      Kept s (request_startCall s base v26 v20) := by
  let t := advanceData s (sitePC base 59) .x10 v26
  let u := advanceData t (sitePC base 60) .x11 v20
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 58] t := by
    have run := move_register (region _ (.refl s) rfl) 58 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x20 = some v20 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v20
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 59] u := by
    have run := move_register (region _ kt rfl) 59 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) v20 rfl h1
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 60] (request_startCall s base v26 v20) :=
    request_start_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (jump)),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.LookupAdvance.RISCV64
