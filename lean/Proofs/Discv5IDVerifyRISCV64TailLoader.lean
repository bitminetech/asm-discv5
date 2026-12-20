import Proofs.Discv5IDVerifyRISCV64Read
import Proofs.Discv5IDVerifyRISCV64EntryLoader
import Proofs.Discv5IDVerifyRISCV64ExitPath

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

theorem tail_grants_of_loader {linked : LinkLayout} {s : CPU}
    (pc : s.pc = linkedAddress linked + 0x74#64)
    (siteLoaded : ∀ site ∈ sites linked,
      let a := linkedAddress linked + BitVec.ofNat 64 site.offset
      a.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := a} ∧
        instructionBits s.mem a = site.encoding.fetchResult)
    (execImage : ∀ j < (image linked).length, (s.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true)
    (stackReads : ∀ j < 13, (Access.read (s.reg 2 + BitVec.ofNat 64 (j * 8)) .double).permitted s.mem = true) :
    FetchForBlock s (statusSites linked (decide (s.reg 10 = 0))) ∧
      FetchForBlock (statusExit s) (exitSuffix linked) := by
  constructor
  · apply block_grants_of_loader (status_layout linked _).1
      (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
      (status_pc_before linked (linkedAddress linked) s pc) siteLoaded execImage
    intro a found
    have noData (ok : Bool) : Reseed.RISCV64.dataTrace (statusOps ok) s = [] := by
      cases ok <;> rfl
    rw [noData] at found
    exact (List.not_mem_nil found).elim
  · have changedPC : (statusExit s).pc = linkedAddress linked + 0x78#64 := by
      rw [status_effect]
      change s.pc + 4 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have sameMemory : (statusExit s).mem = s.mem := by rw [status_effect]
    have sameSP : (statusExit s).reg 2 = s.reg 2 := by
      simp (config := {decide := true}) [status_effect, CPU.put, CPU.reg, CPU.advance]
    have loadedAfter : ∀ site ∈ sites linked,
        let a := linkedAddress linked + BitVec.ofNat 64 site.offset
        a.toNat % 2 = 0 ∧ WrapperFetchPermission {statusExit s with pc := a} ∧
          instructionBits (statusExit s).mem a = site.encoding.fetchResult := by
      intro site member
      obtain ⟨align, exec, bits⟩ := siteLoaded site member
      refine ⟨align, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro h
        simpa only [sameMemory] using exec.word h
      · intro h
        simpa only [sameMemory] using exec.low h
      · intro h notCompressed
        rw [sameMemory] at notCompressed ⊢
        exact exec.high h notCompressed
      · exact sameMemory.symm ▸ bits
    apply block_grants_of_loader (exit_ops linked) (fun _ h => List.mem_of_mem_drop h)
      (exit_pc_before linked (linkedAddress linked) (statusExit s) changedPC) loadedAfter
      (fun i inside => sameMemory.symm ▸ execImage i inside)
    intro a member
    rw [exit_data] at member
    simp only [List.mem_map, List.mem_range] at member
    obtain ⟨p, ⟨j, within, rfl⟩, rfl⟩ := member
    rw [sameMemory, sameSP]
    exact stackReads j within

end Discv5.IDVerify.RISCV64
