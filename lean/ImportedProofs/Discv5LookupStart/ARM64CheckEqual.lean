import ImportedProofs.Discv5LookupStart.ARM64Store

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem equal_safe (i : Fin 11)
    (pc : s.pc = (equalAddress initial.pc) + BitVec.ofNat 64 (4 * i.val))
    (grant : Granted initial (observe initial.pc s Model.ByteEqual.ARM64.instructions[i.val]!)) :
    Safe initial s Model.ByteEqual.ARM64.instructions[i.val]! := by
  obtain ⟨j,hj⟩ := i
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.cbz .W64 false (.gpr 2) 28)
    exact conditional_fixed _ _ _ _
  · change Safe initial s (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldr .W32 .B8 false (.gpr 5) (.PostIndex (.gpr 1) 1))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩

end Discv5.CandidateInsert.ARM64
