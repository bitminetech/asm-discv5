import Proofs.Discv5NodeAddRISCV64FitsLease
import Proofs.Discv5NodeAddRISCV64FitsPrepare
import Proofs.Discv5NodeAddRISCV64Prelude

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem fits_entry {p : Placement} {s t : Machine} {base bucket excluded : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : FitsLoans p s t)
    (pc : t.regs.get? .PC = some (childPC base .fits))
    (sp : t.regs.get? .x2 = some (localStack s).base) (ra : t.regs.get? .x1 = some (resumePC base offset))
    (context : t.regs.get? .x10 = some (scratchBase s))
    (candidate : t.regs.get? .x11 = some (endpointBuffer s).base)
    (label : t.regs.get? .x12 = some bucket) (exclude : t.regs.get? .x13 = some excluded)
    (family : (Discv5.IPFits.RISCV64.candidate p t).family = 4 ∨
      (Discv5.IPFits.RISCV64.candidate p t).family = 6)
    (policy : Discv5.IPFits.RISCV64.policy p t = (tableView p s).policy)
    (present : SavedPresence t) (actualCall : offset = 108 ∨ offset = 142)
    (platform : Discv5.IPFits.RISCV64.Boundary p t (childPC base .fits)) :
    Discv5.IPFits.RISCV64.Entry p t (childPC base .fits) := by
  have callerValid := entry.textValid (childCode base .fits) (by simp [codeRegions])
  have lanValid := entry.textValid (lanCode base) (by simp [codeRegions])
  have prefixValid := entry.textValid (prefixCode base) (by simp [codeRegions])
  have callerNat : (childPC base .fits).toNat = base.toNat - 320 := by
    apply BitVec.toNat_sub_of_le
    change 320 ≤ base.toNat
    have low := entry.codeBelow
    omega
  have link : Discv5.IPFits.RISCV64.returnPC t = resumePC base offset := by
    simp [Discv5.IPFits.RISCV64.returnPC,ra]
  have currentSP : Discv5.IPFits.RISCV64.stackPointer t = (localStack s).base := by
    simp [Discv5.IPFits.RISCV64.stackPointer,sp]
  have rootValid := entry.textValid (callerCode base) (by simp [codeRegions])
  have callerEnd : base.toNat + 356 ≤ 2^64 := rootValid
  have after : base.toNat ≤ (resumePC base offset).toNat ∧
      (resumePC base offset).toNat % 2 = 0 := by
    have offsetBound : offset + 4 < 356 ∧ (offset + 4) % 2 = 0 := by
      rcases actualCall with rfl | rfl <;> decide
    have align := entry.alignment
    unfold resumePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show offset + 4 < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + (offset + 4) < 2^64 by omega)]
    omega
  have linkText (i : Nat) (fit : i < 4) : (callerCode base).Contains (resumePC base offset + BitVec.ofNat 64 i) := by
    unfold resumePC
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply offset_in_region rootValid
    change offset + 4 + i < 356
    rcases actualCall with rfl | rfl <;> omega
  refine {
    pc := pc
    alignment := ?_
    callerValid := callerValid
    lanValid := lanValid
    prefixValid := prefixValid
    codeBelow := ?_
    callerLoaded := ?_
    lanLoaded := ?_
    prefixLoaded := ?_
    stackReg := currentSP ▸ sp
    stackAligned := ?_
    stackLower := ?_
    contextReg := by simp [context]
    candidateReg := loans.candidate ▸ candidate
    bucketReg := by simp [label]
    excludeReg := by simp [exclude]
    contextAligned := by simpa [context] using entry.scratchAligned
    candidateAligned := loans.candidate.symm ▸ (endpoint_buffer_geometry entry).2.1
    stateAligned := loans.state.symm ▸ entry.stateAligned
    contextValid := ?_
    candidateValid := loans.candidate.symm ▸ (endpoint_buffer_geometry entry).1
    tableValid := ?_
    candidateFamily := family
    prefixFits := ?_
    linkReg := link ▸ ra
    linkAligned := ?_
    linkExecutable := ?_
    linkApart := ?_
    saved := present
    platform := platform
  }
  · rw [callerNat]
    have aligned := entry.alignment
    have low := entry.codeBelow
    omega
  · rw [callerNat]
    have low := entry.codeBelow
    omega
  · intro i fit
    have sameImage : Discv5.IPFits.Image.riscv64 = Discv5.IPFits.RISCV64.Image.riscv64 := by decide +kernel
    have imageBound : Discv5.IPFits.RISCV64.Image.riscv64.length ≤ 320 := by decide +kernel
    have code : Text base (childPC base .fits + BitVec.ofNat 64 i) :=
      fits_code_in (.inl (offset_in_region callerValid (show i < 320 by omega)))
    refine (code_unchanged entry frame code).trans ((entry.childLoaded .fits i ?_).trans ?_)
    · simpa [childBytes,sameImage] using fit
    · simp [childBytes,sameImage,List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem fit]
  · intro i fit
    have imageBound : Discv5.IPLAN.Image.riscv64.length ≤ 172 := by decide +kernel
    have code : Text base (Discv5.IPFits.RISCV64.lanTarget (childPC base .fits) + BitVec.ofNat 64 i) :=
      fits_code_in (.inr (.inl (offset_in_region lanValid (show i < 172 by omega))))
    refine (code_unchanged entry frame code).trans ((entry.lanLoaded i ?_).trans ?_)
    · simpa [Discv5.IPLAN.RISCV64.imageBytes] using fit
    · simp [Discv5.IPLAN.RISCV64.imageBytes,List.getElem!_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_getElem fit]
  · intro i fit
    have imageBound : Discv5.Model.PrefixEqual.Image.riscv64Bytes.length ≤ 60 := by decide +kernel
    have code : Text base (Discv5.IPFits.RISCV64.prefixTarget (childPC base .fits) + BitVec.ofNat 64 i) :=
      fits_code_in (.inr (.inr (offset_in_region prefixValid (show i < 60 by omega))))
    refine (code_unchanged entry frame code).trans ((entry.prefixLoaded i ?_).trans ?_)
    · simpa [Discv5.Model.PrefixEqual.RISCV64.linkedBytes] using fit
    · simp [Discv5.Model.PrefixEqual.RISCV64.linkedBytes,List.getElem!_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_getElem fit]
  · rw [currentSP,local_stack_nat entry]
    have aligned := entry.stackAligned
    have low := entry.stackBelow
    omega
  · rw [currentSP,local_stack_nat entry]
    have low := entry.stackBelow
    omega
  · have root := entry.readValid (scratch s) (by simp [readRegions])
    change (scratchBase s).toNat + 32 ≤ 2^64 at root
    simp only [context,Option.getD_some]
    omega
  · rw [loans.state]
    exact entry.stateExtent
  · rw [policy]
    unfold Discv5.IPFits.Policy.prefix
    split
    · have upper := entry.prefix4
      omega
    · exact entry.prefix6
  · apply halfword_aligned_of_toNat
    rw [link]
    exact after.2
  · rw [link]
    have atReturn : (callerCode base).Contains (resumePC base offset) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using linkText 0 (by decide)
    exact (entry.platform.execGrant _ ⟨callerCode base,by simp [codeRegions],atReturn⟩).1
  · rw [link]
    constructor
    · rintro (main | lan | pre)
      · have hi := main.2
        change (resumePC base offset).toNat < (childPC base .fits).toNat + 320 at hi
        rw [callerNat] at hi
        have low := entry.codeBelow
        omega
      · have hi := lan.2
        change (resumePC base offset).toNat <
          ((childPC base .fits) - 240#64).toNat + 172 at hi
        have low := entry.codeBelow
        rw [BitVec.toNat_sub_of_le (show (240#64).toNat ≤ (childPC base .fits).toNat by
          rw [callerNat]; change 240 ≤ base.toNat - 320; omega),callerNat] at hi
        change _ < base.toNat - 320 - 240 + 172 at hi
        omega
      · have hi := pre.2
        change (resumePC base offset).toNat <
          ((childPC base .fits) - 64#64).toNat + 60 at hi
        have low := entry.codeBelow
        rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ (childPC base .fits).toNat by
          rw [callerNat]; change 64 ≤ base.toNat - 320; omega),callerNat] at hi
        change _ < base.toNat - 320 - 64 + 60 at hi
        omega
    · intro i fit owned
      exact entry.stackApart (callerCode base) (by simp [codeRegions]) _
        (fits_stack_in loans owned) (linkText i fit)

end Discv5.NodeAdd.RISCV64
