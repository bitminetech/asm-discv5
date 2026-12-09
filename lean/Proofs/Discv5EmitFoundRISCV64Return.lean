import Proofs.Discv5EmitFoundRISCV64Restore
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement restorePC restored restored_mem restored_keep restored_pc stackPointer
  savedGpr saved_put add_immediate put_replace)

set_option Elab.async false
set_option maxRecDepth 6000

def released (s t : Machine) (base : Address) : Machine :=
  put (put (prepared base 50 (restored s t (restoreBase base) 13)) .x2 (stackPointer s)) .PC (sitePC base 51)

def returned (s t : Machine) (base : Address) : Machine :=
  put (put (released s t base) .nextPC (link s)) .PC (link s)

def returnTrace (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  restoreTrace s base 13 (by decide) ++ [event base 50, event base 51]

theorem release_stack {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ReturnReady p s t base) :
    BodyReplay base (link s) (restored s t (restoreBase base) 13) [event base 50] (released s t base) ∧
      Frame p s (released s t base) := by
  let before := restored s t (restoreBase base) 13
  let after := prepared base 50 before
  have restores : t.regs.get? .PC = some (restorePC (restoreBase base) 0) := by
    rw [restore_address]
    exact ready.pc
  have pc := restored_pc (s := s) restores 13
  rw [restore_address] at pc
  have sp := (restored_keep s t (restoreBase base) 13 .x2 (.inl rfl)).trans ready.sp
  have afterSP : after.regs.get? .x2 = some (stack s).base :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans sp
  have loaded : (rX_bits (.Regidx 2)).run after = .ok (stack s).base after := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read after .x2 _ afterSP]
  have sum : (stack s).base + (112 : BitVec 12).signExtend 64 = stackPointer s := BitVec.sub_add_cancel _ _
  have written : (wX_bits (.Regidx 2) ((stack s).base + (112 : BitVec 12).signExtend 64)).run after =
      .ok () (put after .x2 (stackPointer s)) := by rw [sum]; rfl
  have effect : (executeScalar (siteAt 50).scalar).run after = .ok (.Retire_Success ()) (put after .x2 (stackPointer s)) :=
    add_immediate 112 _ _ _ loaded written
  have next : (put after .x2 (stackPointer s)).regs.get? .nextPC = some (sitePC base 51) := by
    rw [read_put_other _ .x2 .nextPC _ (by decide)]
    have adj : fallPC base 50 = sitePC base 51 := by
      change base + 130#64 + 2#64 = base + 132#64
      rw [BitVec.add_assoc]
      rfl
    rw [← adj]
    exact read_put _ _ _
  have frame := restore_frame ready.frame base 13
  have path := step_with_entry entry frame (site_mem 50) pc effect next
  have obs : observed before (sitePC base 50) (siteAt 50) = event base 50 := rfl
  change BodyReplay base (link s) before [observed before (sitePC base 50) (siteAt 50)] _ at path
  rw [obs] at path
  exact ⟨path, (((frame.put .nextPC _ rfl).put .x2 _ rfl).put .PC _ rfl)⟩

theorem released_abi {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (i : Nat) (fit : i < 13) : savedGpr (released s t base) i = savedGpr s i := by
  unfold released prepared
  rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  exact restoration_abi entry 13 i (by decide) fit

theorem retire_return {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s (released s t base)) :
    BodyReplay base (link s) (released s t base) [event base 51] (returned s t base) ∧ Frame p s (returned s t base) := by
  let u := released s t base
  let prep := prepared base 51 u
  have pc : u.regs.get? .PC = some (sitePC base 51) := read_put _ _ _
  have ra : u.regs.get? .x1 = some (link s) := (released_abi entry 0 (by decide)).trans entry.linkReg
  have before := frame.put .nextPC (fallPC base 51) rfl
  obtain ⟨compressed, pads⟩ := entry.platform.profile prep before.stable.1
  have effect : (executeScalar (siteAt 51).scalar).run prep = .ok (.Retire_Success ()) (put u .nextPC (link s)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run prep = _
    have native := run_link_return prep (link s) (fallPC base 51)
      ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _)
      (halfword_aligned_of_toNat _ entry.linkAligned) compressed pads
    simpa only [prep, prepared, put_replace] using native
  have path := step_with_entry entry frame (site_mem 51) pc effect (read_put _ _ _)
  have obs : observed u (sitePC base 51) (siteAt 51) = event base 51 := rfl
  change BodyReplay base (link s) u [observed u (sitePC base 51) (siteAt 51)] _ at path
  rw [obs] at path
  exact ⟨path, (frame.put .nextPC _ rfl).put .PC _ rfl⟩

theorem return_path {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ReturnReady p s t base) :
    BodyReplay base (link s) t (returnTrace s base) (returned s t base) ∧ Frame p s (returned s t base) := by
  obtain ⟨release, frame⟩ := release_stack entry ready
  obtain ⟨finish, finalFrame⟩ := retire_return entry frame
  exact ⟨(restore_path entry ready 13 (by decide)).append (release.append finish), finalFrame⟩

theorem returned_mem (s t : Machine) (base : Address) : (returned s t base).mem = t.mem :=
  restored_mem s t (restoreBase base) 13

theorem returned_saved {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (i : Nat) (fit : i < 13) : savedGpr (returned s t base) i = savedGpr s i := by
  unfold returned
  rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
  exact released_abi entry i fit

theorem returned_abi {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    (returned s t base).regs.get? .PC = some (link s) ∧
    (returned s t base).regs.get? .x2 = s.regs.get? .x2 ∧
    ∀ i < 13, savedGpr (returned s t base) i = savedGpr s i := by
  refine ⟨read_put _ _ _, ?_, returned_saved entry⟩
  unfold returned released
  rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
    read_put_other _ _ _ _ (by decide), read_put _ _ _, entry.stackReg]

end Discv5.EmitFound.RISCV64
