import Proofs.Discv5OnPingRISCV64Prepare

namespace Discv5.OnPing.RISCV64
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

variable {p : Placement} {s : Machine} {base stop work field ptr : Address}

def fieldCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x11 1
  called u (childPC base .field) (sitePC base 17)

def fieldEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16]

theorem field_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg_work : s.regs.get? .x10 = some work)
    (aligned : Sail.BitVec.access (childPC base .field) 0 = 0#1) :
    BodyReplay base stop s (fieldEvents base) (fieldCall s base work) ∧
      Kept s (fieldCall s base work) := by
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x11 1
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 15] u := by
    have run := add_register_immediate (region _ kt rfl) 15 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 16] (fieldCall s base work) :=
    call (region _ ku rfl) 16 17 (read_put _ _ _) .field (-672) rfl rfl rfl aligned
      (region _ (kept_put ku .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def uintCall (s : Machine) (base field work : Address) :=
  let t := advanceData s (sitePC base 18) .x11 field
  let u := advanceData t (sitePC base 19) .x10 work
  called u (childPC base .uint) (sitePC base 20)

def uintEvents (base : Address) : List Access :=
  [mark base 17,mark base 18,mark base 19]

theorem uint_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 17))
    (arg_field : s.regs.get? .x10 = some field) (arg_work : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .uint) 0 = 0#1) :
    BodyReplay base stop s (uintEvents base) (uintCall s base field work) ∧
      Kept s (uintCall s base field work) := by
  let t := advanceData s (sitePC base 18) .x11 field
  let u := advanceData t (sitePC base 19) .x10 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 17] t := by
    have run := move_register (region _ (.refl s) rfl) 17 pc
      (.Regidx 10) (.Regidx 11) field rfl arg_field
    rw [registerStep,fallPC,pc_add _ 17 18 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some work := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_work
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 18] u := by
    have run := move_register (region _ kt rfl) 18 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) work rfl h1
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 19] (uintCall s base field work) :=
    call (region _ ku rfl) 19 20 (read_put _ _ _) .uint (-616) rfl rfl rfl aligned
      (region _ (kept_put ku .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def identifierCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 22) .x18 (work+32)
  let u := advanceData t (sitePC base 23) .x10 work
  called u (childPC base .identifier) (sitePC base 24)

def identifierEvents (base : Address) : List Access :=
  [mark base 21,mark base 22,mark base 23]

theorem identifier_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (arg_work : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .identifier) 0 = 0#1) :
    BodyReplay base stop s (identifierEvents base) (identifierCall s base work) ∧
      Kept s (identifierCall s base work) := by
  let t := advanceData s (sitePC base 22) .x18 (work+32)
  let u := advanceData t (sitePC base 23) .x10 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 21] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 21 pc
      (.Regidx 26) (.Regidx 18) 32 work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some work := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_work
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 22] u := by
    have run := move_register (region _ kt rfl) 22 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) work rfl h1
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 23] (identifierCall s base work) :=
    call (region _ ku rfl) 23 24 (read_put _ _ _) .identifier (-148) rfl rfl rfl aligned
      (region _ (kept_put ku .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def replyCall (s : Machine) (base ptr work : Address) :=
  let t := advanceData s (sitePC base 37) .x12 ptr
  let u := advanceData t (sitePC base 38) .x10 work
  let v := advanceData u (sitePC base 39) .x11 2
  called v (childPC base .reply) (sitePC base 40)

def replyEvents (base : Address) : List Access :=
  [mark base 36,mark base 37,mark base 38,mark base 39]

theorem reply_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36))
    (arg_ptr : s.regs.get? .x10 = some ptr) (arg_work : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .reply) 0 = 0#1) :
    BodyReplay base stop s (replyEvents base) (replyCall s base ptr work) ∧
      Kept s (replyCall s base ptr work) := by
  let t := advanceData s (sitePC base 37) .x12 ptr
  let u := advanceData t (sitePC base 38) .x10 work
  let v := advanceData u (sitePC base 39) .x11 2
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 36] t := by
    have run := move_register (region _ (.refl s) rfl) 36 pc
      (.Regidx 10) (.Regidx 12) ptr rfl arg_ptr
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x26 = some work := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_work
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 37] u := by
    have run := move_register (region _ kt rfl) 37 (read_put _ _ _)
      (.Regidx 26) (.Regidx 10) work rfl h1
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 38] v := by
    have run := add_register_immediate (region _ ku rfl) 38 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 2 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 39] (replyCall s base ptr work) :=
    call (region _ kv rfl) 39 40 (read_put _ _ _) .reply (-280) rfl rfl rfl aligned
      (region _ (kept_put kv .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnPing.RISCV64
