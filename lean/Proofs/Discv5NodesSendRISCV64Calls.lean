import Proofs.Discv5NodesSendRISCV64Prepare

namespace Discv5.NodesSend.RISCV64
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

variable {p : Placement} {s : Machine} {base stop work lo hi total size ptr src : Address}

def identifierCall (s : Machine) (base work lo hi total size : Address) :=
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x9 lo
  let v := advanceData u (sitePC base 17) .x18 hi
  let w := advanceData v (sitePC base 18) .x19 total
  let z := advanceData w (sitePC base 19) .x20 size
  called z (childPC base .identifier) (sitePC base 20)

def identifierEvents (base : Address) : List Access :=
  [mark base 14,mark base 15,mark base 16,mark base 17,mark base 18,mark base 19]

theorem identifier_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg_work : s.regs.get? .x10 = some work) (arg_lo : s.regs.get? .x11 = some lo) (arg_hi : s.regs.get? .x12 = some hi) (arg_total : s.regs.get? .x13 = some total) (arg_size : s.regs.get? .x14 = some size)
    (aligned : Sail.BitVec.access (childPC base .identifier) 0 = 0#1) :
    BodyReplay base stop s (identifierEvents base) (identifierCall s base work lo hi total size) ∧
      Kept s (identifierCall s base work lo hi total size) := by
  let t := advanceData s (sitePC base 15) .x26 work
  let u := advanceData t (sitePC base 16) .x9 lo
  let v := advanceData u (sitePC base 17) .x18 hi
  let w := advanceData v (sitePC base 18) .x19 total
  let z := advanceData w (sitePC base 19) .x20 size
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 14] t := by
    have run := move_register (region _ (.refl s) rfl) 14 pc
      (.Regidx 10) (.Regidx 26) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 14 15 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x11 = some lo := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_lo
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 15] u := by
    have run := move_register (region _ kt rfl) 15 (read_put _ _ _)
      (.Regidx 11) (.Regidx 9) lo rfl h1
    rw [registerStep,fallPC,pc_add _ 15 16 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x12 = some hi := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_hi
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 16] v := by
    have run := move_register (region _ ku rfl) 16 (read_put _ _ _)
      (.Regidx 12) (.Regidx 18) hi rfl h2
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
  have h4 : w.regs.get? .x14 = some size := by
    unfold w v u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_size
  have kz : Kept s z := advance_kept kw _ _ _ rfl
  have r4 : BodyReplay base stop w [mark base 18] z := by
    have run := move_register (region _ kw rfl) 18 (read_put _ _ _)
      (.Regidx 14) (.Regidx 20) size rfl h4
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have jump : BodyReplay base stop z [mark base 19] (identifierCall s base work lo hi total size) :=
    call (region _ kz rfl) 19 20 (read_put _ _ _) .identifier (-710) rfl rfl rfl aligned
      (region _ (kept_put kz .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append jump)))),kept_put (kept_put (kept_put kz .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def scalarCall (s : Machine) (base total : Address) :=
  let t := advanceData s (sitePC base 21) .x11 total
  called t (childPC base .scalar) (sitePC base 22)

def scalarEvents (base : Address) : List Access :=
  [mark base 20,mark base 21]

theorem scalar_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (arg_total : s.regs.get? .x19 = some total)
    (aligned : Sail.BitVec.access (childPC base .scalar) 0 = 0#1) :
    BodyReplay base stop s (scalarEvents base) (scalarCall s base total) ∧
      Kept s (scalarCall s base total) := by
  let t := advanceData s (sitePC base 21) .x11 total
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 20] t := by
    have run := move_register (region _ (.refl s) rfl) 20 pc
      (.Regidx 19) (.Regidx 11) total rfl arg_total
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 21] (scalarCall s base total) :=
    call (region _ kt rfl) 21 22 (read_put _ _ _) .scalar (-11964) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append jump,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def headerCall (s : Machine) (base size : Address) :=
  let t := advanceData s (sitePC base 23) .x11 size
  let u := advanceData t (sitePC base 24) .x12 192
  called u (childPC base .header) (sitePC base 25)

def headerEvents (base : Address) : List Access :=
  [mark base 22,mark base 23,mark base 24]

theorem header_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (arg_size : s.regs.get? .x20 = some size)
    (aligned : Sail.BitVec.access (childPC base .header) 0 = 0#1) :
    BodyReplay base stop s (headerEvents base) (headerCall s base size) ∧
      Kept s (headerCall s base size) := by
  let t := advanceData s (sitePC base 23) .x11 size
  let u := advanceData t (sitePC base 24) .x12 192
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 22] t := by
    have run := move_register (region _ (.refl s) rfl) 22 pc
      (.Regidx 20) (.Regidx 11) size rfl arg_size
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 23] u := by
    have run := add_register_immediate (region _ kt rfl) 23 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 192 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 24] (headerCall s base size) :=
    call (region _ ku rfl) 24 25 (read_put _ _ _) .header (-12166) rfl rfl rfl aligned
      (region _ (kept_put ku .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def recordCall (s : Machine) (base work : Address) :=
  let t := advanceData s (sitePC base 34) .x10 work
  called t (childPC base .record) (sitePC base 35)

def recordEvents (base : Address) : List Access :=
  [mark base 33,mark base 34]

theorem record_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 33))
    (arg_work : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .record) 0 = 0#1) :
    BodyReplay base stop s (recordEvents base) (recordCall s base work) ∧
      Kept s (recordCall s base work) := by
  let t := advanceData s (sitePC base 34) .x10 work
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 33] t := by
    have run := move_register (region _ (.refl s) rfl) 33 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 33 34 _ rfl] at run
    exact run
  have jump : BodyReplay base stop t [mark base 34] (recordCall s base work) :=
    call (region _ kt rfl) 34 35 (read_put _ _ _) .record (-116) rfl rfl rfl aligned
      (region _ (kept_put kt .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append jump,kept_put (kept_put (kept_put kt .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def copyCall (s : Machine) (base size src ptr : Address) :=
  let t := advanceData s (sitePC base 36) .x12 size
  let u := advanceData t (sitePC base 37) .x11 src
  let v := advanceData u (sitePC base 38) .x10 ptr
  called v (childPC base .copy) (sitePC base 39)

def copyEvents (base : Address) : List Access :=
  [mark base 35,mark base 36,mark base 37,mark base 38]

theorem copy_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg_size : s.regs.get? .x11 = some size) (arg_src : s.regs.get? .x10 = some src) (arg_ptr : s.regs.get? .x21 = some ptr)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (copyEvents base) (copyCall s base size src ptr) ∧
      Kept s (copyCall s base size src ptr) := by
  let t := advanceData s (sitePC base 36) .x12 size
  let u := advanceData t (sitePC base 37) .x11 src
  let v := advanceData u (sitePC base 38) .x10 ptr
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 35] t := by
    have run := move_register (region _ (.refl s) rfl) 35 pc
      (.Regidx 11) (.Regidx 12) size rfl arg_size
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x10 = some src := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_src
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 36] u := by
    have run := move_register (region _ kt rfl) 36 (read_put _ _ _)
      (.Regidx 10) (.Regidx 11) src rfl h1
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x21 = some ptr := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_ptr
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 37] v := by
    have run := move_register (region _ ku rfl) 37 (read_put _ _ _)
      (.Regidx 21) (.Regidx 10) ptr rfl h2
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 38] (copyCall s base size src ptr) :=
    call (region _ kv rfl) 38 39 (read_put _ _ _) .copy (-12430) rfl rfl rfl aligned
      (region _ (kept_put kv .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def replyCall (s : Machine) (base work ptr : Address) :=
  let t := advanceData s (sitePC base 43) .x10 work
  let u := advanceData t (sitePC base 44) .x11 4
  let v := advanceData u (sitePC base 45) .x12 ptr
  called v (childPC base .reply) (sitePC base 46)

def replyEvents (base : Address) : List Access :=
  [mark base 42,mark base 43,mark base 44,mark base 45]

theorem reply_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (arg_work : s.regs.get? .x26 = some work) (arg_ptr : s.regs.get? .x21 = some ptr)
    (aligned : Sail.BitVec.access (childPC base .reply) 0 = 0#1) :
    BodyReplay base stop s (replyEvents base) (replyCall s base work ptr) ∧
      Kept s (replyCall s base work ptr) := by
  let t := advanceData s (sitePC base 43) .x10 work
  let u := advanceData t (sitePC base 44) .x11 4
  let v := advanceData u (sitePC base 45) .x12 ptr
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 42] t := by
    have run := move_register (region _ (.refl s) rfl) 42 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 43] u := by
    have run := add_register_immediate (region _ kt rfl) 43 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x21 = some ptr := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_ptr
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 44] v := by
    have run := move_register (region _ ku rfl) 44 (read_put _ _ _)
      (.Regidx 21) (.Regidx 12) ptr rfl h2
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 45] (replyCall s base work ptr) :=
    call (region _ kv rfl) 45 46 (read_put _ _ _) .reply (-862) rfl rfl rfl aligned
      (region _ (kept_put kv .nextPC _ rfl) rfl).compressed
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.NodesSend.RISCV64
