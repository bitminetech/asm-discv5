import Proofs.Discv5NodesPackRISCV64Read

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

variable {p : Placement} {s : Machine} {base stop work count send total idx packets : Address}

def init (base work count send total : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x9 count
  let v := advanceData u (sitePC base 17) .x18 send
  let w := advanceData v (sitePC base 18) .x19 total
  let z := advanceData w (sitePC base 19) .x20 0
  let v6 := advanceData z (sitePC base 20) .x21 0
  v6

def initTrace (base : Address) : List Access := [mark base 14,mark base 15,mark base 16,mark base 17,mark base 18,mark base 19]

theorem init_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg_work : s.regs.get? .x10 = some work) (arg_count : s.regs.get? .x11 = some count) (arg_send : s.regs.get? .x12 = some send) (arg_total : s.regs.get? .x13 = some total) :
    BodyReplay base stop s (initTrace base) (init base work count send total s) ∧ Kept s (init base work count send total s) ∧
      (init base work count send total s).regs.get? .PC = some (sitePC base 20) := by
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x9 count
  let v := advanceData u (sitePC base 17) .x18 send
  let w := advanceData v (sitePC base 18) .x19 total
  let z := advanceData w (sitePC base 19) .x20 0
  let v6 := advanceData z (sitePC base 20) .x21 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x11 = some count := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_count
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 15] u := by
    have run := move_register (region _ kt rfl) 15 (read_put _ _ _)
      (.Regidx 11) (.Regidx 9) count rfl h1
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x12 = some send := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_send
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 16] v := by
    have run := move_register (region _ ku rfl) 16 (read_put _ _ _)
      (.Regidx 12) (.Regidx 18) send rfl h2
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have h3 : v.regs.get? .x13 = some total := by
    unfold v u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_total
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have r3 : BodyReplay base stop v [mark base 17] w := by
    have run := move_register (region _ kv rfl) 17 (read_put _ _ _)
      (.Regidx 13) (.Regidx 19) total rfl h3
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have kz : Kept s z := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 18] z := by
    have run := add_register_immediate (region _ kw rfl) 18 (read_put _ _ _)
      (.Regidx 0) (.Regidx 20) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have kv6 : Kept s v6 := advance_kept kz _ _ _ rfl
  have r5 : BodyReplay base stop z [mark base 19] v6 := by
    have run := add_register_immediate (region _ kz rfl) 19 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),kv6,read_put _ _ _⟩

def beginGroup (base idx : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 21) .x22 idx
  let u := advanceData t (sitePC base 22) .x23 0
  u

def beginGroupTrace (base : Address) : List Access := [mark base 20,mark base 21]

theorem beginGroup_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (arg_idx : s.regs.get? .x20 = some idx) :
    BodyReplay base stop s (beginGroupTrace base) (beginGroup base idx s) ∧ Kept s (beginGroup base idx s) ∧
      (beginGroup base idx s).regs.get? .PC = some (sitePC base 22) := by
  let t := advanceData s (sitePC base 21) .x22 idx
  let u := advanceData t (sitePC base 22) .x23 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 20] t := by
    have run := move_register (region _ (.refl s) rfl) 20 pc
      (.Regidx 20) (.Regidx 22) idx rfl arg_idx
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 21] u := by
    have run := add_register_immediate (region _ kt rfl) 21 (read_put _ _ _)
      (.Regidx 0) (.Regidx 23) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  exact ⟨r0.append (r1),ku,read_put _ _ _⟩

def countGroup (base packets : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 38) .x21 (packets+1)
  t

def countGroupTrace (base : Address) : List Access := [mark base 37]

theorem countGroup_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37))
    (arg_packets : s.regs.get? .x21 = some packets) :
    BodyReplay base stop s (countGroupTrace base) (countGroup base packets s) ∧ Kept s (countGroup base packets s) ∧
      (countGroup base packets s).regs.get? .PC = some (sitePC base 38) := by
  let t := advanceData s (sitePC base 38) .x21 (packets+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 37] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 37 pc
      (.Regidx 21) (.Regidx 21) 1 packets rfl arg_packets
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  exact ⟨r0,kt,read_put _ _ _⟩

def result (base packets : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 47) .x10 packets
  t

def resultTrace (base : Address) : List Access := [mark base 46]

theorem result_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (arg_packets : s.regs.get? .x21 = some packets) :
    BodyReplay base stop s (resultTrace base) (result base packets s) ∧ Kept s (result base packets s) ∧
      (result base packets s).regs.get? .PC = some (sitePC base 47) := by
  let t := advanceData s (sitePC base 47) .x10 packets
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 46] t := by
    have run := move_register (region _ (.refl s) rfl) 46 pc
      (.Regidx 21) (.Regidx 10) packets rfl arg_packets
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  exact ⟨r0,kt,read_put _ _ _⟩

end Discv5.NodesPack.RISCV64
