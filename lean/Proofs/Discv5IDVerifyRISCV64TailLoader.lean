import Proofs.Discv5IDVerifyRISCV64EntryLoader
import Proofs.Discv5IDVerifyRISCV64ExitPath

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

private theorem span_eager (memory : Memory) (a : Addr) (n : Nat) :
    memory.allNoLazyFree a n = true ↔
      ∀ i < n, memory.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  induction n generalizing a with
  | zero => simp [Arm64.Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · intro ⟨head, tail⟩ i bound
      cases i with
      | zero => simpa using head
      | succ i =>
        rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact tail i (by omega)
    · intro eager
      refine ⟨by simpa using eager 0 (by omega), fun i bound => ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact eager (1 + i) (by omega)

theorem restore_read_with_permissions {before after : Memory} {address : Addr} {width : Width}
    (same : ∀ i < width.bytes,
      before.perm (address + BitVec.ofNat 64 i) = after.perm (address + BitVec.ofNat 64 i))
    (eager : ∀ i < width.bytes, before.isLazyFree (address + BitVec.ofNat 64 i) = false →
      after.isLazyFree (address + BitVec.ofNat 64 i) = false)
    (allowed : (Access.read address width).permitted before = true) :
    (Access.read address width).permitted after = true := by
  simp only [Access.permitted, Arm64.Memory.canRead, Bool.and_eq_true] at allowed ⊢
  obtain ⟨aligned, read, eagerBefore⟩ := allowed
  refine ⟨aligned, (Crypto.ARM64.Imported.allPerm_true_iff after (·.r) address width.bytes).mpr ?_,
    (span_eager after address width.bytes).mpr ?_⟩
  · intro i within
    rw [← same i within]
    exact (Crypto.ARM64.Imported.allPerm_true_iff before (·.r) address width.bytes).mp read i within
  · intro i within
    exact eager i within ((span_eager before address width.bytes).mp eagerBefore i within)

theorem restore_read_from_cells {before after : Memory} {address : Addr} {width : Width}
    (cells : ∀ i < width.bytes,
      after.cells (address + BitVec.ofNat 64 i) = before.cells (address + BitVec.ofNat 64 i))
    (allowed : (Access.read address width).permitted before = true) :
    (Access.read address width).permitted after = true := by
  apply restore_read_with_permissions _ _ allowed
  · intro i within
    simp only [Arm64.Memory.perm, cells i within]
  · intro i within prior
    simpa only [Arm64.Memory.isLazyFree, cells i within] using prior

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
