import ImportedProofs.Discv5LookupStart.ARM64Store

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem copy_safe (i : Fin 12)
    (pc : s.pc = (copyAddress initial.pc) + BitVec.ofNat 64 (4 * i.val))
    (grant : Granted initial (observe initial.pc s Copy.ARM64.instructions[i.val]!)) :
    Safe initial s Copy.ARM64.instructions[i.val]! := by
  obtain ⟨j,hj⟩ := i
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .CC 20)
    exact branch_fixed _ _
  · change Safe initial s (.ldr .W64 .X64 false .x3 (.PostIndex .x1 8))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.str .X64 .x3 (.PostIndex .x0 8))
    apply store8_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
    simp [storeSite,pc]
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · change Safe initial s (.cbz .W64 false .x2 20)
    exact conditional_fixed _ _ _ _
  · change Safe initial s (.ldr .W32 .B8 false .x3 (.PostIndex .x1 1))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.str .B8 .x3 (.PostIndex .x0 1))
    apply store1_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
    simp [storeSite,pc]
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · exact ⟨rfl,fun _ _ => rfl⟩

end Discv5.CandidateInsert.ARM64
