import Proofs.Discv5NodeAddRISCV64CountLease
import Proofs.Discv5NodeAddRISCV64FindGeometry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem count_child_table {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ctx : t.regs.get? .x10 = some (scratchBase s)) :
    Discv5.Requirements.NodeCount.RISCV64.scratchExtent t = ⟨scratchBase s,16⟩ ∧
    Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t = tableLoan p s ∧
    mappedBytes (view p t) (Discv5.Model.NodeCount.RISCV64.scratchRead t) 8 = stateBase p s := by
  have context : Discv5.Model.NodeCount.RISCV64.scratch t = scratchBase s := by
    simp [Discv5.Model.NodeCount.RISCV64.scratch,ctx]
  have pointer : mappedBytes (view p t) (Discv5.Model.NodeCount.RISCV64.scratchRead t) 8 = stateBase p s := by
    unfold Discv5.Model.NodeCount.RISCV64.scratchRead
    rw [context]
    exact state_pointer entry frame
  refine ⟨by simp [Discv5.Requirements.NodeCount.RISCV64.scratchExtent,context],?_,pointer⟩
  unfold Discv5.Requirements.NodeCount.RISCV64.tableExtent Discv5.Model.NodeCount.RISCV64.tableBase
  rw [pointer]
  rfl

theorem count_entry {p : Placement} {s t : Machine} {base bucket : Address} {phase : CountPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .count))
    (ra : t.regs.get? .x1 = some (resumePC base phase.offset))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (ctx : t.regs.get? .x10 = some (scratchBase s)) (label : t.regs.get? .x11 = some bucket)
    (kind : t.regs.get? .x12 = some (phase.kind.signExtend 64))
    (environment : Discv5.Model.NodeCount.RISCV64.ReplayEnvironment (view p t) t (childPC base .count)
      (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t)
      (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t)) :
    Discv5.Requirements.NodeCount.RISCV64.Entry (view p t) t := by
  obtain ⟨ctxLoan, tableLoanEq, pointer⟩ := count_child_table entry frame ctx
  have context : Discv5.Model.NodeCount.RISCV64.scratch t = scratchBase s := by
    simp [Discv5.Model.NodeCount.RISCV64.scratch,ctx]
  have table : Discv5.Model.NodeCount.RISCV64.tableBase (view p t) t = tableBase p s := by
    unfold Discv5.Model.NodeCount.RISCV64.tableBase
    rw [pointer]
    rfl
  have childPC : Discv5.Model.NodeCount.RISCV64.pc t = childPC base .count := by
    simp [Discv5.Model.NodeCount.RISCV64.pc,pc]
  have link : Discv5.Model.NodeCount.RISCV64.link t = resumePC base phase.offset := by
    simp [Discv5.Model.NodeCount.RISCV64.link,ra]
  have text := entry.textValid (callerCode base) (by simp [codeRegions])
  have callerEnd : base.toNat + 356 ≤ 2^64 := text
  have resumeBounds : phase.offset + 4 < 356 ∧ (phase.offset + 4) % 2 = 0 := by cases phase <;> decide
  have resumeNat : (resumePC base phase.offset).toNat = base.toNat + (phase.offset + 4) := by
    unfold resumePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show phase.offset + 4 < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + (phase.offset + 4) < 2^64 by omega)]
  have childNat : (RISCV64.childPC base .count).toNat = base.toNat - 656 := by
    apply BitVec.toNat_sub_of_le
    change 656 ≤ base.toNat
    have below := entry.codeBelow
    omega
  have tableNat : (tableBase p s).toNat = (stateBase p s).toNat + 2096 := by
    have fit := entry.stateExtent
    unfold tableBase Discv5.IPFits.RISCV64.tableBase
    rw [BitVec.toNat_add]
    change ((stateBase p s).toNat + 2096) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine {
    environment := childPC.symm ▸ environment
    atPC := childPC.symm ▸ pc
    scratchRegister := context.symm ▸ ctx
    bucketRegister := by simp [Discv5.Model.NodeCount.RISCV64.bucket,label]
    kindRegister := by simp [Discv5.Model.NodeCount.RISCV64.kind,kind]
    returnRegister := link.symm ▸ ra
    scratchValid := ?_
    tableValid := tableLoanEq ▸ entry.readValid (tableLoan p s) (by simp [readRegions])
    stateOffsetValid := ?_
    scratchAligned := ?_
    tableAligned := ?_
    tableNonzero := ?_
    stackAlign := ?_
    returnAligned := ?_
    returnExecutable := ?_
    returnOutside := ?_
  }
  · rw [ctxLoan]
    have valid := entry.readValid (scratch s) (by simp [readRegions])
    change (scratchBase s).toNat + 32 ≤ 2^64 at valid
    change (scratchBase s).toNat + 16 ≤ 2^64
    omega
  · rw [pointer]
    have extent := entry.stateExtent
    change (stateBase p s).toNat + 2096 < 2^64
    omega
  · rw [Discv5.Model.NodeCount.RISCV64.scratchRead,context]
    exact aligned_add (by decide) entry.scratchAligned (by decide)
  · rw [table,tableNat]
    have aligned := entry.stateAligned
    omega
  · rw [table]
    intro zero
    have bad := congrArg BitVec.toNat zero
    rw [tableNat] at bad
    change _ = 0 at bad
    omega
  · refine ⟨_,sp,?_⟩
    rw [local_stack_nat entry]
    have aligned := entry.stackAligned
    have below := entry.stackBelow
    omega
  · apply halfword_aligned_of_toNat
    rw [link,resumeNat]
    have aligned := entry.alignment
    omega
  · rw [link]
    exact (entry.platform.execGrant _ ⟨callerCode base,by simp [codeRegions],offset_in_region text resumeBounds.1⟩).1
  · intro site member equal
    have within := (Discv5.Model.NodeCount.RISCV64.site_bounds member).2.2
    have length : Discv5.Model.NodeCount.RISCV64.linkedBytes.length ≤ 88 := by decide +kernel
    have bound : site.offset < 88 := by omega
    have bad := congrArg BitVec.toNat equal
    have below := entry.codeBelow
    rw [link,resumeNat,childPC,BitVec.toNat_add,childNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat - 656 + site.offset < 2^64 by omega)] at bad
    omega

end Discv5.NodeAdd.RISCV64
