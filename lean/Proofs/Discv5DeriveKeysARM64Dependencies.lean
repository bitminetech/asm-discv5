import Proofs.Discv5DeriveKeysARM64Limit

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
open Crypto.Poly1305.ARM64 (run_append)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {h : Resources layout s} {k : Resources layout t}

/-- The straight-line ranges below are shared by all link layouts.
    Each check ties the selected range to its full decoded instruction list. -/
def common : Crypto.HMACSHA256.Routine := ⟨0, (bytes .linuxNode).toArray⟩

def Checked (off : Nat) (code : List Instr) (before : List Reg) : Prop :=
  decodeRange common off code.length = some code ∧
  rangeDependenciesWithin common off code.length before [] = true

theorem Checked.agree {off : Nat} {code : List Instr} {before : List Reg}
    (check : Checked off code before)
    (left : (runDecoded code s).status = .Running) (right : (runDecoded code t).status = .Running)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (agree : RegistersAgree before s t) :
    decodedEvents code s = decodedEvents code t := by
  have shape (z : State) : runRange common off code.length z = some (runDecoded code z) := by
    rw [runRange, check.1]
    rfl
  have same := (range_agree_on check.2 (shape s) (shape t) left right pc sp agree).1
  simpa only [rangeEvents, check.1, Option.getD_some] using same

theorem setup_check (b : Setup) : Checked b.offset b.code [.sp] := by
  cases b <;> unfold Checked <;> decide +kernel

theorem post_save_check : Checked 32 (entryCode.drop 8) [.sp] := by
  unfold Checked; decide +kernel

theorem publish_check : Checked 312 publishCode [.sp, .x23] := by
  unfold Checked; decide +kernel

theorem test_check : Checked 92 testCode [] := by
  unfold Checked; decide +kernel

theorem call_public (edge : Call) (layout : LinkLayout) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (edge.instruction layout) s =
      instructionObservation (edge.instruction layout) t := by
  simp only [Call.instruction, instructionObservation, execInstWithSvc, State.writeReg64,
    State.setPC, dataAccesses, pc, sp]

theorem setup_public (layout : LinkLayout) (b : Setup)
    (first : Staged b s u (b.prepare u)) (second : Staged b t v (b.prepare v))
    (pc : s.pc = t.pc) (stack : frameSP s = frameSP t)
    (before : u.pc = v.pc) (sp : u.sp = v.sp) :
    b.observations layout u = b.observations layout v := by
  have body := (setup_check b).agree (s := u) (t := v) first.active.live second.active.live
    before sp (by simp [RegistersAgree, State.readReg64, sp])
  have jump := call_public b.edge layout (s := b.prepare u) (t := b.prepare v)
    (by rw [first.pc, second.pc, pc]) (by rw [first.active.stack, second.active.stack, stack])
  rw [Setup.observations, Setup.observations, body, jump]

end Discv5.DeriveKeys.ARM64
