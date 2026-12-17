import Proofs.Discv5NodesPackRISCV64Prepare

namespace Discv5.NodesPack.RISCV64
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

variable {p : Placement} {s : Machine} {base stop work first idx total bytes : Address}

def recordCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 30) .x10 work
  called t (childPC base .record) (sitePC base 31)

def recordEvents (base : Address) : List Access :=
  [mark base 29,mark base 30]

theorem record_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 29))
    (arg_work : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .record) 0 = 0#1) :
    BodyReplay base stop s (recordEvents base) (recordCall s base work) ∧
      Kept s (recordCall s base work) := by
  let t := advanceData s (sitePC base 30) .x10 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 29] t := by
    have run := move_register (region _ (.refl s) rfl) 29 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 30] (recordCall s base work) :=
    call (region _ kt rfl) 30 31 (read_put _ _ _) .record (-244) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append jump,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def sendCall (s : Machine) (base work first idx total bytes : Address) :=
  let t := advanceData s (sitePC base 40) .x10 work
  let u := advanceData t (sitePC base 41) .x11 first
  let v := advanceData u (sitePC base 42) .x12 idx
  let w := advanceData v (sitePC base 43) .x13 total
  let z := advanceData w (sitePC base 44) .x14 bytes
  called z (childPC base .send) (sitePC base 45)

def sendEvents (base : Address) : List Access :=
  [mark base 39,mark base 40,mark base 41,mark base 42,mark base 43,mark base 44]

theorem send_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39))
    (arg_work : s.regs.get? .x26 = some work) (arg_first : s.regs.get? .x22 = some first) (arg_idx : s.regs.get? .x20 = some idx) (arg_total : s.regs.get? .x19 = some total) (arg_bytes : s.regs.get? .x23 = some bytes)
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s (sendEvents base) (sendCall s base work first idx total bytes) ∧
      Kept s (sendCall s base work first idx total bytes) := by
  let t := advanceData s (sitePC base 40) .x10 work
  let u := advanceData t (sitePC base 41) .x11 first
  let v := advanceData u (sitePC base 42) .x12 idx
  let w := advanceData v (sitePC base 43) .x13 total
  let z := advanceData w (sitePC base 44) .x14 bytes
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 39] t := by
    have run := move_register (region _ (.refl s) rfl) 39 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x22 = some first := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_first
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 40] u := by
    have run := move_register (region _ kt rfl) 40 (read_put _ _ _)
      (.Regidx 22) (.Regidx 11) first rfl h1
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x20 = some idx := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_idx
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 41] v := by
    have run := move_register (region _ ku rfl) 41 (read_put _ _ _)
      (.Regidx 20) (.Regidx 12) idx rfl h2
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have h3 : v.regs.get? .x19 = some total := by
    unfold v u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_total
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 42] w := by
    have run := move_register (region _ kv rfl) 42 (read_put _ _ _)
      (.Regidx 19) (.Regidx 13) total rfl h3
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have h4 : w.regs.get? .x23 = some bytes := by
    unfold w v u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_bytes
  have kz : Kept s z := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 43] z := by
    have run := move_register (region _ kw rfl) 43 (read_put _ _ _)
      (.Regidx 23) (.Regidx 14) bytes rfl h4
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have jump : BodyReplay base stop z [mark base 44] (sendCall s base work first idx total bytes) :=
    call (region _ kz rfl) 44 45 (read_put _ _ _) .send (-250) rfl rfl rfl aligned
      (region _ (kept_put kz .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append jump)))),kept_put (kept_put (kept_put kz .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesPack.RISCV64
