import ImportedProofs.Discv5LookupStart.ARM64Store

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem caller_safe (i : Fin 73)
    (pc : s.pc = initial.pc + BitVec.ofNat 64 (4 * i.val))
    (grant : Granted initial (observe initial.pc s instructions[i.val]!)) :
    Safe initial s instructions[i.val]! := by
  obtain ⟨j,hj⟩ := i
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 ∨ j = 64 ∨ j = 65 ∨ j = 66 ∨ j = 67 ∨ j = 68 ∨ j = 69 ∨ j = 70 ∨ j = 71 ∨ j = 72 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Safe initial s (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)))
    exact save_registers _ _ _ grant
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
    exact pair_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
  · change Safe initial s (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
    exact pair_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
  · change Safe initial s (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
    exact pair_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
  · change Safe initial s (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64))
    exact pair_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
  · change Safe initial s (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80))
    exact pair_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.cbz .W64 true .x0 200)
    exact conditional_fixed _ _ _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.cbz .W64 true .x0 184)
    exact conditional_fixed _ _ _ _
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 48))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .CS 40)
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.cbz .W64 true .x0 12)
    exact conditional_fixed _ _ _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .CS 124)
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .CC 8)
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.bCond .LS 36)
    exact branch_fixed _ _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.str .X64 (.gpr 9) (.Offset (.gpr 23) 104))
    apply store8_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
    simp [storeSite,pc,sitePC]
  · change Safe initial s (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 48))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdr]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.str .X64 (.gpr 9) (.Offset (.gpr 19) 48))
    apply store8_fixed _ _ _ grant (fun _ => rfl) (fun _ => rfl)
    simp [storeSite,pc,sitePC]
  · exact ⟨rfl,fun _ _ => rfl⟩
  · exact plain_jump _
  · exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · change Safe initial s (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96))
    simp only [Safe,Program.evalInst,execInstWithSvc,execLdp,Bool.false_eq_true,if_false]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    split <;> exact ⟨rfl,fun _ _ => rfl⟩
  · exact ⟨rfl,fun _ _ => rfl⟩

end Discv5.CandidateInsert.ARM64
