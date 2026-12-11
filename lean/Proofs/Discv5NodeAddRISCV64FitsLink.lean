import Proofs.Discv5NodeAddRISCV64FitsBodySites

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc jal_form load_word_result aligned_add)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem fits_restore_link {p : Placement} {root initial s t : Machine} {base fall : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p root base enr) (frame : Frame p root s)
    (child : Discv5.IPFits.RISCV64.Entry p initial (childPC base .fits))
    (spills : Discv5.IPFits.RISCV64.SpillsIntact p initial s)
    (stack : s.regs.get? .x2 = some (Discv5.IPFits.RISCV64.stack initial).base)
    (grant : SpanOf (Readable p root) (Discv5.IPFits.RISCV64.stack initial).base 8)
    (executed : (executeScalar (.LOAD (0,.Regidx 2,.Regidx 1,false,8))).run (put s .nextPC fall) =
      .ok (.Retire_Success ()) t) : decodeGPR t (.Regidx 1) = some (Discv5.IPFits.RISCV64.returnPC initial) := by
  let sp := (Discv5.IPFits.RISCV64.stack initial).base
  have aligned : sp.toNat % 8 = 0 := by
    change (Discv5.IPFits.RISCV64.stackPointer initial - 112#64).toNat % 8 = 0
    rw [BitVec.sub_eq_add_neg]
    exact aligned_add (by decide) (by have := child.stackAligned; omega) (by decide)
  have known : decodeGPR (put s .nextPC fall) (.Regidx 2) = some sp := by
    rw [decodeGPR_put_pc]
    exact stack
  have width : SpanOf (Readable p root) (sp + (0 : BitVec 12).signExtend 64) 8 := by
    simpa only [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero] using grant
  have data := mapped_word_load entry (frame.put .nextPC fall rfl).1 _ sp 0 known width
    (by simpa only [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero] using aligned)
  have expected := load_word_result 0 (.Regidx 2) (.Regidx 1) _ data
  change (executeScalar (.LOAD (0,.Regidx 2,.Regidx 1,false,8))).run (put s .nextPC fall) = _ at expected
  have exactState := (EStateM.Result.ok.inj (executed.symm.trans expected)).2
  rw [exactState,decodeGPR_assign_same]
  change some (mappedBytes (view p s) (sp + 0#64) 8) = some (Discv5.IPFits.RISCV64.returnPC initial)
  rw [BitVec.add_zero]
  have saved := Discv5.IPFits.RISCV64.saved_word child spills 0 (by decide)
  change mappedBytes (view p s) (sp + 0#64) 8 = Discv5.IPFits.RISCV64.snapshot initial 0 at saved
  rw [BitVec.add_zero] at saved
  rw [saved]
  rfl

theorem fits_saved_link {p : Placement} {root initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p root base enr) (frame : Frame p root s)
    (child : Discv5.IPFits.RISCV64.Entry p initial (childPC base .fits))
    {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites) {off : Nat}
    (edge : off ∈ fitsSuccessors site) (high : 280 < off)
    (saved : 280 < site.offset → decodeGPR s (.Regidx 1) = some (Discv5.IPFits.RISCV64.returnPC initial))
    (spills : Discv5.IPFits.RISCV64.SpillsIntact p initial s)
    (stack : site.offset ≠ 308 → s.regs.get? .x2 = some (Discv5.IPFits.RISCV64.stack initial).base)
    (grant : EventGranted p root base (Discv5.IPFits.RISCV64.observed s
      (childPC base .fits + BitVec.ofNat 64 site.offset) site))
    {fall : Address}
    (executed : (executeScalar site.scalar).run (put s .nextPC fall) = .ok (.Retire_Success ()) t)
    (effect : FitsBodyEffect (put s .nextPC fall) t site) :
    decodeGPR t (.Regidx 1) = some (Discv5.IPFits.RISCV64.returnPC initial) := by
  rcases fits_return_register_edge member edge high with ⟨atRestore,restore⟩ | ⟨past,fixed⟩
  · have sp := stack (by omega)
    have read : (Discv5.IPFits.RISCV64.observed s (childPC base .fits + BitVec.ofNat 64 site.offset) site).read =
        some ((Discv5.IPFits.RISCV64.stack initial).base,8) := by
      unfold Discv5.IPFits.RISCV64.observed Discv5.IPFits.RISCV64.effectiveAddress Discv5.Bucket.RISCV64.observe
      rw [restore]
      change some (((s.regs.get? .x2).getD 0) + 0#64,8) = _
      rw [sp,BitVec.add_zero]
      rfl
    have span : SpanOf (Readable p root) (Discv5.IPFits.RISCV64.stack initial).base 8 :=
      fun i fit => (grant.2.1 _ _ read i fit).1
    rw [restore] at executed
    exact fits_restore_link entry frame child spills sp span executed
  · rw [effect.unchanged (.Regidx 1) (fun dst written => (fixed dst written).symm),decodeGPR_put_pc]
    exact saved past

theorem update_even (a : Address) (even : Sail.BitVec.access a 0 = 0#1) : Sail.BitVec.update a 0 0#1 = a := by
  have mask : Sail.BitVec.update a 0 0#1 = a &&& ~~~1#64 := by
    simp [Sail.BitVec.update,Sail.BitVec.updateSubrange',BitVec.and_comm]
  rw [mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lsb : a.getLsbD 0 = false := by
    change BitVec.ofBool (a.getLsbD 0) = 0#1 at even
    cases h : a.getLsbD 0 <;> simp_all
  rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_one]
  by_cases zero : i = 0
  · subst i
    rw [lsb]
    rfl
  · simp [zero,hi]

theorem fits_jal_link {p : Placement} {root s exec : Machine} {base addr fall : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p root base enr) (frame : Frame p root s)
    (pc : s.regs.get? .PC = some addr) (imm : BitVec 21)
    (even : addr.toNat % 2 = 0) (immEven : (imm.signExtend 64).toNat % 2 = 0)
    (executed : (executeScalar (.JAL (imm,.Regidx 1))).run (put s .nextPC fall) = .ok (.Retire_Success ()) exec) :
    decodeGPR exec (.Regidx 1) = some fall := by
  have before : (put s .nextPC fall).regs.get? .PC = some addr :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have capable := (entry.platform.profile _ (frame.put .nextPC fall rfl).1.1).1
  have aligned : Discv5.SetEndpoint.RISCV64.JumpAligned addr (.JAL (imm,.Regidx 1)) :=
    jump_aligned addr _ even immEven
  have exactState := jal_form before (read_put _ _ _) aligned capable executed
  rw [exactState,decodeGPR_assign_same]
  rfl

end Discv5.NodeAdd.RISCV64
