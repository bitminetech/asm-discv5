import Proofs.Discv5NodeAddRISCV64BucketLease

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem bucket_entry {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .bucket))
    (ra : t.regs.get? .x1 = some (resumePC base 128))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (left : t.regs.get? .x10 = some (stateBase p s))
    (right : t.regs.get? .x11 = some (enrBase s))
    (saved : ∀ i < 13, ∃ v, savedGpr t i = some v) :
    Discv5.Bucket.RISCV64.Entry p t (childPC base .bucket) := by
  have low := entry.codeBelow
  have aligned := entry.alignment
  have codeNat : (childPC base .bucket).toNat = base.toNat - 880 :=
    BitVec.toNat_sub_of_le (show 880 ≤ base.toNat by omega)
  have logNat : (Discv5.Bucket.RISCV64.target (childPC base .bucket)).toNat = base.toNat - 7568 := by
    have enough : (6688#64 : Address) ≤ childPC base .bucket := by
      change 6688 ≤ (childPC base .bucket).toNat
      rw [codeNat]
      omega
    change (childPC base .bucket - 6688#64).toNat = _
    rw [BitVec.toNat_sub_of_le enough, codeNat]
    change base.toNat - 880 - 6688 = _
    omega
  have retEq : Discv5.LogDistance.RISCV64.link t = resumePC base 128 := by
    simp [Discv5.LogDistance.RISCV64.link,ra]
  have leftEq : Discv5.LogDistance.RISCV64.pointer t = stateBase p s := by
    simp [Discv5.LogDistance.RISCV64.pointer,left]
  have rightEq : Discv5.LogDistance.RISCV64.rightPointer t = enrBase s := by
    simp [Discv5.LogDistance.RISCV64.rightPointer,right]
  have stackEq : Discv5.Bucket.RISCV64.stackPointer t = (localStack s).base := by
    simp [Discv5.Bucket.RISCV64.stackPointer,sp]
  have loans := bucket_loans sp left right
  have retNat : (resumePC base 128).toNat = base.toNat + 132 := by
    have valid := entry.textValid (callerCode base) (by simp [codeRegions])
    change base.toNat + 356 ≤ 2^64 at valid
    unfold resumePC
    rw [BitVec.toNat_add]
    change (base.toNat + 132) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  refine {
    pc := pc
    alignment := by rw [codeNat]; omega
    callerValid := entry.textValid (childCode base .bucket) (by simp [codeRegions])
    calleeValid := entry.textValid (logCode base) (by simp [codeRegions])
    calleeBelow := by rw [codeNat]; omega
    callerLoaded := ?_
    calleeLoaded := ?_
    codeApart := ?_
    stackReg := stackEq ▸ sp
    stackAligned := ?_
    stackLower := ?_
    stackApart := fun _ own => ⟨bucket_stack_not_code entry loans own, bucket_stack_not_input entry loans own⟩
    leftReg := leftEq ▸ left
    rightReg := rightEq ▸ right
    stateExtent := ?_
    leftValid := ?_
    rightValid := ?_
    linkReg := retEq ▸ ra
    linkAligned := by rw [retEq,retNat]; omega
    linkExecutable := ?_
    linkApart := ?_
    saved := saved
    platform := bucket_boundary entry frame loans
  }
  · intro i hi
    have h : i < (childBytes .bucket).length := by simpa [childBytes] using hi
    have fit : i < 84 := by
      have len : (childBytes .bucket).length ≤ 84 := by decide +kernel
      omega
    have text : Text base (childPC base .bucket + BitVec.ofNat 64 i) :=
      ⟨childCode base .bucket, by simp [codeRegions], offset_in_region
        (entry.textValid (childCode base .bucket) (by simp [codeRegions])) fit⟩
    exact (code_unchanged entry frame text).trans ((entry.childLoaded .bucket i h).trans (by
      simp [childBytes,List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]))
  · intro i hi
    have fit : i < 64 := by
      have len : Discv5.LogDistance.Image.riscv64Bytes.length ≤ 64 := by decide +kernel
      omega
    have text : Text base ((logCode base).base + BitVec.ofNat 64 i) :=
      ⟨logCode base, by simp [codeRegions], offset_in_region (entry.textValid (logCode base) (by simp [codeRegions])) fit⟩
    exact (code_unchanged entry frame text).trans (entry.logLoaded i hi)
  · intro addr hlog hbucket
    have hi := hlog.2
    have lo := hbucket.1
    change addr.toNat < (Discv5.Bucket.RISCV64.target (childPC base .bucket)).toNat + 64 at hi
    change (childPC base .bucket).toNat ≤ addr.toNat at lo
    rw [logNat] at hi
    rw [codeNat] at lo
    omega
  · rw [stackEq,local_stack_nat entry]
    have a := entry.stackAligned
    have b := entry.stackBelow
    omega
  · rw [stackEq,local_stack_nat entry]
    have b := entry.stackBelow
    omega
  · rw [leftEq]
    have valid := entry.readValid (stateHeader p s) (by simp [readRegions])
    change (stateBase p s).toNat + 2096 ≤ 2^64 at valid
    omega
  · rw [loans.localId]
    have valid := entry.readValid (stateHeader p s) (by simp [readRegions])
    change (stateBase p s).toNat + 2096 ≤ 2^64 at valid
    change (stateBase p s + 72#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((stateBase p s).toNat + 72) % 2^64 + 32 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [loans.candidate]
    have valid := entry.readValid (enrInput s) (by simp [readRegions])
    change (enrBase s).toNat + 128 ≤ 2^64 at valid
    change (enrBase s).toNat + 32 ≤ 2^64
    omega
  · rw [retEq]
    have within : (callerCode base).Contains (resumePC base 128) :=
      offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) (show 132 < 356 by decide)
    exact (entry.platform.execGrant _ ⟨callerCode base, by simp [codeRegions], within⟩).1
  · rw [retEq]
    constructor
    · rintro (own | own)
      · have hi := own.2
        change (resumePC base 128).toNat < (childPC base .bucket).toNat + 84 at hi
        rw [retNat,codeNat] at hi
        omega
      · have hi := own.2
        change (resumePC base 128).toNat < (Discv5.Bucket.RISCV64.target (childPC base .bucket)).toNat + 64 at hi
        rw [retNat,logNat] at hi
        omega
    · intro i fit owned
      have within : (callerCode base).Contains (resumePC base 128 + BitVec.ofNat 64 i) := by
        change (callerCode base).Contains (base + BitVec.ofNat 64 132 + BitVec.ofNat 64 i)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions])) (show 132 + i < 356 by omega)
      exact entry.stackApart (callerCode base) (by simp [codeRegions]) _
        (bucket_stack_in loans owned) within

end Discv5.NodeAdd.RISCV64
