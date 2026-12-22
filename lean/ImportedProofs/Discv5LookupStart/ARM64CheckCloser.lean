import ImportedProofs.Discv5LookupStart.ARM64Store

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem closer_safe (i : Fin 17)
    (pc : s.pc = (closerAddress initial.pc) + BitVec.ofNat 64 (4 * i.val))
    (grant : Granted initial (observe initial.pc s Model.Closer.ARM64.instructions[i.val]!)) :
    Safe initial s Model.Closer.ARM64.instructions[i.val]! := by
  obtain ⟨j,hj⟩ := i
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 4) (.RegOffset (.gpr 0) (.gpr 3) .UXTX 0))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 5) (.RegOffset (.gpr 1) (.gpr 3) .UXTX 0))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 6) (.RegOffset (.gpr 2) (.gpr 3) .UXTX 0))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .NE 24)
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .CC (-44#64))
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩

end Discv5.CandidateInsert.ARM64
