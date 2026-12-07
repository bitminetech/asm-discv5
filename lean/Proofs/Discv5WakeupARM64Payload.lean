import Proofs.Discv5WakeupARM64Restore
import Proofs.Discv5WakeupARM64Invoke

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance store_gpr)
open Discv5.Bucket.ARM64 (Access)

def payloadAddress (s : State) : Address := s.readReg64 .x0 + 16

def payloadTrace (base : Address) (s : State) : List Access :=
  [plain base 32] ++
    if s.readReg64 .x0 = 0#64 then []
    else [⟨sitePC base 33, none, some (payloadAddress s, 8)⟩]

def afterPayload (base : Address) (s : State) : State :=
  if s.readReg64 .x0 = 0#64 then s.setPC (sitePC base 34)
  else (s.setMem (s.mem.write64 (payloadAddress s) (s.readReg64 (.gpr 20)))).setPC (sitePC base 34)

theorem payload {base stop : Address} {s : State} (cursor : Cursor base stop 32 s)
    (grant : s.readReg64 .x0 ≠ 0#64 → s.mem.canWrite (payloadAddress s) 8 = true) :
    Replay base stop s (payloadTrace base s) (afterPayload base s) := by
  let j : Site := if s.readReg64 .x0 = 0#64 then 34 else 33
  let branch := s.setPC (sitePC base j)
  have effect : (program base).evalInst instructions[32]! s = branch := by
    change (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 8#64) else s.advancePC) = _
    by_cases zero : s.readReg64 .x0 = 0#64
    · have test : (s.readReg64 .x0 == 0#64) = true := beq_iff_eq.mpr zero
      rw [test, if_pos rfl, cursor.here]
      have destination : j = 34 := if_pos zero
      change s.setPC (sitePC base 32 + 8#64) = s.setPC (sitePC base j)
      rw [destination]
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    · have test : (s.readReg64 .x0 == 0#64) = false := by simpa [beq_iff_eq] using zero
      rw [test]
      change s.setPC (s.pc + 4#64) = s.setPC (sitePC base j)
      rw [cursor.here, site_advance, show j = 33 from if_neg zero]
      rfl
  have first := cursor.step effect (event:=plain base 32)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have next : Cursor base stop j branch := cursor.advance rfl rfl rfl
  by_cases zero : s.readReg64 .x0 = 0#64
  · unfold payloadTrace afterPayload
    rw [if_pos zero, if_pos zero, List.append_nil]
    have destination : j = 34 := if_pos zero
    simpa only [branch, destination] using first
  · have destination : j = 33 := if_neg zero
    have at33 : Cursor base stop 33 branch := destination ▸ next
    have store : (program base).evalInst instructions[33]! branch = afterPayload base s := by
      change (Discv5.Action.ARM64.program base).evalInst (.str .X64 (.gpr 20) (.Offset (.gpr 0) 16)) branch = _
      rw [store_gpr base branch 20 0 16 (grant zero)]
      change (s.setMem (s.mem.write64 (payloadAddress s) (s.readReg64 (.gpr 20)))).setPC (branch.pc + 4#64) = _
      rw [at33.here, site_advance, afterPayload, if_neg zero]
      rfl
    have second := at33.step store (event:=⟨sitePC base 33, none, some (payloadAddress s, 8)⟩)
      (by change (⟨branch.pc, none, some (payloadAddress s, 8)⟩ : Access) = _; rw [at33.here]; rfl)
    unfold payloadTrace
    rw [if_neg zero]
    exact first.append second

end Discv5.Wakeup.ARM64
