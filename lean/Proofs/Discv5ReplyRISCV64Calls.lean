import Proofs.Discv5ReplyRISCV64Prepare

namespace Discv5.Reply.RISCV64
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

def finishCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 15) .x26 work
  called t (childPC base .finishMessage) (sitePC base 16)

def sendCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 17) .x10 work
  let u := advanceData t (sitePC base 18) .x11 (work+176)
  let v := advanceData u (sitePC base 19) .x12 (work+32)
  called v (childPC base .send) (sitePC base 20)

def finishEvents (base : Address) := [mark base 14,mark base 15]
def sendEvents (base : Address) := [mark base 16,mark base 17,mark base 18,mark base 19]

variable {p : Placement} {s : Machine} {base stop work : Address}

theorem finish_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14)) (arg : s.regs.get? .x10 = some work)
    (aligned : Sail.BitVec.access (childPC base .finishMessage) 0 = 0#1) :
    BodyReplay base stop s (finishEvents base) (finishCall s base work) ∧
      Kept s (finishCall s base work) := by
  let t := advanceData s (sitePC base 15) .x26 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc (.Regidx 10) (.Regidx 26) work rfl arg
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have last : BodyReplay base stop t [mark base 15] (finishCall s base work) :=
    call (region _ kt rfl) 15 16 (read_put _ _ _) .finishMessage (-3470) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨first.append last,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

theorem send_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16)) (arg : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s (sendEvents base) (sendCall s base work) ∧
      Kept s (sendCall s base work) := by
  let t := advanceData s (sitePC base 17) .x10 work
  let u := advanceData t (sitePC base 18) .x11 (work+176)
  let v := advanceData u (sitePC base 19) .x12 (work+32)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have first : BodyReplay base stop s [mark base 16] t := by
    have run := move_register (region _ (.refl s) rfl) 16 pc (.Regidx 26) (.Regidx 10) work rfl arg
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have h : t.regs.get? .x26 = some work :=
    (advance_other s (sitePC base 17) .x10 work .x26 (by decide) (by decide) (by decide)).trans arg
  have second : BodyReplay base stop t [mark base 17] u := by
    have run := add_register_immediate (region _ kt rfl) 17 (read_put _ _ _)
      (.Regidx 26) (.Regidx 11) 176 work rfl h
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have third : BodyReplay base stop u [mark base 18] v := by
    have g : u.regs.get? .x26 = some work :=
      (advance_other t (sitePC base 18) .x11 (work+176) .x26 (by decide) (by decide) (by decide)).trans h
    have run := add_register_immediate (region _ ku rfl) 18 (read_put _ _ _)
      (.Regidx 26) (.Regidx 12) 32 work rfl g
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have last : BodyReplay base stop v [mark base 19] (sendCall s base work) :=
    call (region _ kv rfl) 19 20 (read_put _ _ _) .send (-3324) rfl rfl rfl aligned
      (region _ (kept_put kv .nextPC _ rfl) rfl).compressed
  exact ⟨first.append (second.append (third.append last)),
    kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.Reply.RISCV64
