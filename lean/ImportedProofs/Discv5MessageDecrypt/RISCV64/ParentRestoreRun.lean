import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentGuardRun
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentRestore

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.AES128GCMAD.RISCV64 (Readable)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def finalReturn : Instruction := ⟨.ret, 2⟩

def finalReturnSite (linked : LinkedImage) : Site :=
  (sites linked)[61]'(by cases linked <;> decide +kernel)

theorem return_checked (linked : LinkedImage) :
    ScalarGuardSite linked (finalReturnSite linked) 162 finalReturn := by
  refine ⟨List.getElem_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · cases linked <;> decide +kernel
  · decide +kernel
  · intro s; rfl

theorem restore_executed {linked : LinkedImage} {s t : CPU}
    (atRestore : t.pc = wrappedAddress linked + 132#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) t.mem)
    (executable : t.mem.canExec (wrappedAddress linked) extent = true)
    (sp : t.reg 2#5 = privateStack s)
    (aligned : (t.reg 2#5).toNat % 8 = 0)
    (saves : Readable t.mem (saveBuffer s)) :
    LogicalLocalPath linked (wrappedAddress linked) t (restore linked) (restoredState linked t) ∧
    (restoredState linked t).pc = wrappedAddress linked + 162#64 := by
  unfold restoredState
  have linear : linearSpans 132 (restore linked) 162 := by cases linked <;> decide +kernel
  have permits : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace ((restore linked).filterMap projectedInstruction) t,
      a.permitted t.mem = true := by
    rw [restoration_trace]
    intro a hit
    obtain ⟨i, h, rfl⟩ := List.mem_map.mp hit
    have extent : i < 13 := List.mem_range.mp h
    have addr : (t.reg 2#5 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
      apply aligned_add_eight _ _ aligned
      simp only [BitVec.toNat_ofNat]
      omega
    have read := caller_region_read t.mem (saveBuffer s) saves.valid saves.bytes (8 * i) 8
      (by change 8 * i + 8 ≤ 104; omega)
    rw [(stack_geometry s).1, ← sp] at read
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨addr, read⟩
  exact (LinearMemory.of_trace linear loaded executable permits).replay linear
    (fun _ hit => List.mem_of_mem_drop (List.mem_of_mem_take hit)) (wrapper_fits linked)
    (wrapper_aligned linked) atRestore

theorem final_return_executed {linked : LinkedImage} {s : CPU}
    (atReturn : s.pc = wrappedAddress linked + 162#64)
    (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) extent = true) :
    LogicalLocalPath linked (wrappedAddress linked) s [finalReturnSite linked] (finalReturn.step s) :=
  (return_checked linked).path atReturn loaded executable

#print axioms restore_executed
end Discv5.MessageDecrypt.RISCV64
