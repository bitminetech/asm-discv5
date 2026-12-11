import Proofs.Discv5NodeAddRISCV64FindLease
import Proofs.Discv5SetEndpointRISCV64SitePeer

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.SetEndpoint.RISCV64 (aligned_add)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem find_entry {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (loans : FindLoans p s t)
    (pc : t.regs.get? .PC = some (childPC base .find))
    (ra : t.regs.get? .x1 = some (resumePC base 76))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (argument : t.regs.get? .x10 = some (scratchBase s))
    (needle : t.regs.get? .x11 = some (enrBase s))
    (saved : ∀ i < 13, ∃ v, savedGpr t i = some v) :
    Discv5.NodeFind.RISCV64.Entry p t (childPC base .find) := by
  have low := entry.codeBelow
  have aligned := entry.alignment
  have codeNat : (childPC base .find).toNat = base.toNat - 784 :=
    BitVec.toNat_sub_of_le (show 784 ≤ base.toNat by omega)
  have nestedNat : (childPC base .equal).toNat = base.toNat - 7616 :=
    BitVec.toNat_sub_of_le (show 7616 ≤ base.toNat by omega)
  have retEq : Discv5.LogDistance.RISCV64.link t = resumePC base 76 := by
    simp [Discv5.LogDistance.RISCV64.link,ra]
  have argEq : Discv5.NodeFind.RISCV64.scratch t = scratchBase s := by
    simp [Discv5.NodeFind.RISCV64.scratch,argument]
  have stackEq : Discv5.NodeFind.RISCV64.stackPointer t = (localStack s).base := by
    simp [Discv5.NodeFind.RISCV64.stackPointer,sp]
  have retNat : (resumePC base 76).toNat = base.toNat + 80 := by
    have valid := entry.textValid (callerCode base) (by simp [codeRegions])
    change base.toNat + 356 ≤ 2^64 at valid
    unfold resumePC
    rw [BitVec.toNat_add]
    change (base.toNat + 80) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have nested : Discv5.NodeFind.RISCV64.calleeCode (childPC base .find) = childCode base .equal := by
    unfold Discv5.NodeFind.RISCV64.calleeCode childCode
    rw [find_code_equal]
  have ctxAlignment : (Discv5.NodeFind.RISCV64.context t).toNat % 8 = 0 := by
    rw [loans.context]
    exact aligned_add (by decide) entry.scratchAligned (by decide)
  refine {
    pc := pc
    alignment := by rw [codeNat]; omega
    callerValid := entry.textValid (childCode base .find) (by simp [codeRegions])
    calleeValid := by rw [nested]; exact entry.textValid (childCode base .equal) (by simp [codeRegions])
    calleeBelow := by rw [codeNat]; omega
    callerLoaded := ?_
    calleeLoaded := ?_
    codeApart := ?_
    stackReg := stackEq ▸ sp
    stackAligned := ?_
    stackLower := ?_
    stackApart := fun _ own => ⟨find_stack_not_code entry loans own, find_stack_not_input entry loans own⟩
    contextReg := argEq ▸ argument
    rightReg := loans.needle ▸ needle
    contextValid := ?_
    tableValid := by rw [loans.state]; exact entry.stateExtent
    needleValid := ?_
    contextAligned := ctxAlignment
    linkReg := retEq ▸ ra
    linkAligned := by rw [retEq,retNat]; omega
    linkExecutable := ?_
    linkApart := ?_
    saved := saved
    platform := ?_
  }
  · intro i hi
    have h : i < (childBytes .find).length := by
      simpa [childBytes, Discv5.NodeFind.RISCV64.image] using hi
    have fit : i < 120 := by
      have len : (childBytes .find).length ≤ 120 := by decide +kernel
      omega
    have text : Text base (childPC base .find + BitVec.ofNat 64 i) :=
      ⟨childCode base .find, by simp [codeRegions], offset_in_region
        (entry.textValid (childCode base .find) (by simp [codeRegions])) fit⟩
    exact (code_unchanged entry frame text).trans ((entry.childLoaded .find i h).trans (by
      simp [childBytes, Discv5.NodeFind.RISCV64.image, List.getElem!_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi]))
  · rw [find_code_equal]
    intro i hi
    have fit : i < 36 := by
      have len : (childBytes .equal).length ≤ 36 := by decide +kernel
      exact Nat.lt_of_lt_of_le hi len
    have text : Text base (childPC base .equal + BitVec.ofNat 64 i) :=
      ⟨childCode base .equal, by simp [codeRegions], offset_in_region
        (entry.textValid (childCode base .equal) (by simp [codeRegions])) fit⟩
    exact (code_unchanged entry frame text).trans (entry.childLoaded .equal i hi)
  · rw [nested]
    intro a first second
    have upper := first.2
    have lower := second.1
    change a.toNat < (childPC base .equal).toNat + 36 at upper
    change (childPC base .find).toNat ≤ a.toNat at lower
    rw [codeNat] at lower
    rw [nestedNat] at upper
    omega
  · rw [stackEq, local_stack_nat entry]
    have spAlign := entry.stackAligned
    have spEnough := entry.stackBelow
    omega
  · rw [stackEq, local_stack_nat entry]
    have spEnough := entry.stackBelow
    omega
  · rw [argEq]
    have valid := entry.readValid (scratch s) (by simp [readRegions])
    change (scratchBase s).toNat + 32 ≤ 2^64 at valid
    omega
  · unfold Discv5.NodeFind.RISCV64.needleLoan
    rw [loans.needle]
    have valid := entry.readValid (enrInput s) (by simp [readRegions])
    change (enrBase s).toNat + 128 ≤ 2^64 at valid
    change (enrBase s).toNat + 32 ≤ 2^64
    omega
  · rw [retEq]
    have within : (callerCode base).Contains (resumePC base 76) :=
      offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) (show 80 < 356 by decide)
    exact (entry.platform.execGrant _ ⟨callerCode base, by simp [codeRegions], within⟩).1
  · rw [retEq]
    constructor
    · rintro (own | own)
      · have hi := own.2
        change (resumePC base 76).toNat < (childPC base .find).toNat + 120 at hi
        rw [retNat,codeNat] at hi
        omega
      · rw [nested] at own
        have hi := own.2
        change (resumePC base 76).toNat < (childPC base .equal).toNat + 36 at hi
        rw [retNat,nestedNat] at hi
        omega
    · intro i fit owned
      have within : (callerCode base).Contains (resumePC base 76 + BitVec.ofNat 64 i) := by
        change (callerCode base).Contains (base + BitVec.ofNat 64 80 + BitVec.ofNat 64 i)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) (show 80 + i < 356 by omega)
      exact entry.stackApart (callerCode base) (by simp [codeRegions]) _
        (find_stack_in loans owned) within
  · apply find_boundary entry frame loans _ ctxAlignment
    rw [loans.context]
    intro i fit
    refine ⟨scratch s, by simp [readRegions], ?_⟩
    change (scratch s).Contains (scratchBase s + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in_region (entry.readValid (scratch s) (by simp [readRegions])) (show 8 + i < 32 by omega)

end Discv5.NodeAdd.RISCV64
