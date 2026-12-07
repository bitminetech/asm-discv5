import Proofs.Discv5ENRTextDecodeRISCV64Stack
import Proofs.Discv5BucketRISCV64Restore

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (saveIndex stack restoreValue savedGpr destination snapshot execute_stack_load add_immediate)

def restorePC (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (326 + 2 * i)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | i + 1 => put (restoreValue (put (restored initial start base i) .nextPC (restorePC base (i + 1))) i
      (snapshot initial i)) .PC (restorePC base (i + 1))

theorem restore_opcode (i : Nat) (small : i < 13) :
    ∀ j : Fin 121, j.val = 106 + i →
      (siteAt j).offset = 326 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
      (siteAt j).scalar = .LOAD (BitVec.ofNat 12 (8 * i),.Regidx 2,.Regidx (saveIndex i),false,8) := by
  intro j index
  have same : j = (⟨106 + i,by omega⟩ : Fin 121) := Fin.ext index
  rw [same]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl,rfl,rfl⟩
  | _+13 => omega

private theorem reg_write (s : Machine) (i : Nat) (v : Address) (small : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _+13 => omega

theorem restore_slot {p : Placement} {initial u : Machine} {base : Address} (i : Nat) (small : i < 13)
    (boundary : ExecutionBoundary p u base) (pc : u.regs.get? .PC = some (restorePC base i))
    (load : let staged := put u .nextPC (restorePC base (i + 1))
      (vmem_read (.Regidx 2) ((BitVec.ofNat 12 (8 * i)).signExtend 64) 8 (.Load .Data) false false false).run staged =
        .ok (.Ok (snapshot initial i)) staged) :
    let next := restorePC base (i + 1)
    (retireWithin base).run u = .ok true (put (restoreValue (put u .nextPC next) i (snapshot initial i)) .PC next) := by
  let site := siteAt ⟨106 + i,by omega⟩
  obtain ⟨off,width,instr⟩ := restore_opcode i small ⟨106 + i,by omega⟩ rfl
  let next := restorePC base (i + 1)
  let staged := put u .nextPC next
  let after := restoreValue staged i (snapshot initial i)
  have ip : restorePC base i = base + BitVec.ofNat 64 site.offset := by
    change _ = base + BitVec.ofNat 64 (siteAt ⟨106 + i,by omega⟩).offset
    rw [off]
    rfl
  have nextEq : restorePC base i + BitVec.ofNat 64 site.encoding.width = next := by
    change _ + BitVec.ofNat 64 (siteAt ⟨106 + i,by omega⟩).encoding.width = _
    rw [width,restorePC,BitVec.add_assoc,← BitVec.ofNat_add]
    unfold next restorePC
    congr 2
  have exec : (executeScalar site.scalar).run (put u .nextPC
      (restorePC base i + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after := by
    rw [nextEq]
    change (executeScalar (siteAt ⟨106 + i,by omega⟩).scalar).run staged = _
    rw [instr]
    exact execute_stack_load _ _ _ load (reg_write staged i _ small)
  have target : after.regs.get? .nextPC = some next := by
    unfold after restoreValue
    rw [read_put_other]
    · exact read_put _ _ _
    · have finite : ∀ j : Fin 13, Register.nextPC ≠ destination j.val := by decide +kernel
      exact finite ⟨i,small⟩
  exact retire_fetched (site_mem ⟨106 + i,by omega⟩) boundary ip pc exec target

structure RestoreGrant (p : Placement) (initial start : Machine) (base : Address) : Prop where
  atPC : start.regs.get? .PC = some (restorePC base 0)
  fetchSlot : ∀ i < 13, ExecutionBoundary p (restored initial start base i) base
  loadSlot : ∀ i < 13,
    let staged := put (restored initial start base i) .nextPC (restorePC base (i + 1))
    (vmem_read (.Regidx 2) ((BitVec.ofNat 12 (8 * i)).signExtend 64) 8 (.Load .Data) false false false).run staged =
      .ok (.Ok (snapshot initial i)) staged

theorem restore_prefix {p : Placement} {initial start : Machine} {base : Address}
    (entry : RestoreGrant p initial start base) (n : Nat) (bound : n ≤ 13) :
    RunsFor base n start (restored initial start base n) := by
  induction n with
  | zero => exact .done start
  | succ n ih =>
    have pc : (restored initial start base n).regs.get? .PC = some (restorePC base n) := by
      cases n
      · exact entry.atPC
      · exact read_put _ _ _
    exact .snoc (ih (by omega))
      (restore_slot n (by omega) (entry.fetchSlot n (by omega)) pc (entry.loadSlot n (by omega)))

theorem release_stack {p : Placement} {u : Machine} {base sp : Address}
    (boundary : ExecutionBoundary p u base) (atPC : u.regs.get? .PC = some (base + 352#64))
    (stackReg : u.regs.get? .x2 = some (sp - 112#64)) :
    (retireWithin base).run u = .ok true
      (put (put (put u .nextPC (base+354#64)) .x2 sp) .PC (base+354#64)) := by
  let staged := put u .nextPC (base+354#64)
  have old : staged.regs.get? .x2 = some (sp-112#64) :=
    (read_put_other _ _ _ _ (by decide)).trans stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run staged = .ok (sp-112#64) staged := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x2 _ old]
  have exec : (executeScalar (siteAt 119).scalar).run staged =
      .ok (.Retire_Success ()) (put staged .x2 sp) := by
    change (execute_ITYPE 112 (.Regidx 2) (.Regidx 2) .ADDI).run staged = _
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (sp - 112#64 + 112#64)).run staged = _
    rw [BitVec.sub_add_cancel]
    rfl
  have stagedPC : base + 352#64 + 2#64 = base + 354#64 := by rw [BitVec.add_assoc]; rfl
  have target : (put staged .x2 sp).regs.get? .nextPC = some (base+354#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  apply retire_fetched (site_mem 119) boundary rfl atPC _ target
  change (executeScalar (siteAt 119).scalar).run (put u .nextPC (base+352#64+2#64)) = _
  rwa [stagedPC]

theorem return_link {p : Placement} {u : Machine} {base target : Address}
    (boundary : ExecutionBoundary p u base) (atPC : u.regs.get? .PC = some (base+354#64))
    (link : u.regs.get? .x1 = some target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (put u .nextPC (base+356#64)) =
      .ok true (put u .nextPC (base+356#64)))
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run (put u .nextPC (base+356#64)) =
      .ok false (put u .nextPC (base+356#64))) :
    (retireWithin base).run u = .ok true (put (put (put u .nextPC (base+356#64)) .nextPC target) .PC target) := by
  let staged := put u .nextPC (base+356#64)
  have known : staged.regs.get? .x1 = some target :=
    (read_put_other _ _ _ _ (by decide)).trans link
  have nextPC : staged.regs.get? .nextPC = some (base+356#64) := read_put _ _ _
  have exec := run_link_return staged target _ known nextPC aligned compressed landingPads
  have stagedPC : base + 354#64 + 2#64 = base + 356#64 := by rw [BitVec.add_assoc]; rfl
  apply retire_fetched (site_mem 120) boundary rfl atPC _ (read_put _ _ _)
  change (executeScalar (siteAt 120).scalar).run (put u .nextPC (base+354#64+2#64)) = _
  rw [stagedPC]
  exact exec

end Discv5.ENRTextDecode.RISCV64
