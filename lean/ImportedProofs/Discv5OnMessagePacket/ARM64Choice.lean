import ImportedProofs.Discv5OnMessagePacket.ARM64Refresh

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

structure Continued (work : Address) (s t : State) : Prop where
  context : Context work t
  memory : t.mem = s.mem
  stack : t.sp = s.sp

variable {initial s : State} {work slot : Address}

theorem after_session {value : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .session) s)
    (ctx : Context work s)
    (arg : s.readReg64 (.gpr 0) = value) :
    let t := noSessionState initial.pc value s
    Replay initial.pc (continuation initial) s (noSessionTrace initial.pc) t ∧
    Cursor initial (if value = 0#64 then entrySite .probe else entrySite .decrypt) t ∧ Continued work s t ∧
    t.readReg64 (.gpr 0) = value := by
  obtain ⟨b,last⟩ := noSession_run entry pc arg
  have choice : noSessionTarget value = (if value = 0#64 then entrySite .probe else entrySite .decrypt) := by
    by_cases h : value = 0#64
    · rw [h]; rfl
    · simp only [noSessionTarget,noSessionJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨b,?_,⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩, arg⟩
  · rw [← choice]
    exact last

theorem after_decrypt {status : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .decrypt) s)
    (ctx : Context work s) (saved : s.readReg64 (.gpr 21) = slot)
    (arg : s.readReg64 (.gpr 0) = status) :
    let t := badTagState initial.pc status s
    Replay initial.pc (continuation initial) s (badTagTrace initial.pc) t ∧
    Cursor initial (if status = 0#64 then 23 else entrySite .probe) t ∧ Continued work s t ∧
    t.readReg64 (.gpr 21) = slot := by
  obtain ⟨b,last⟩ := badTag_run entry pc arg
  have choice : badTagTarget status = (if status = 0#64 then 23 else entrySite .probe) := by
    by_cases h : status = 0#64
    · rw [h]; rfl
    · simp only [badTagTarget,badTagJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨b,?_,⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩, saved⟩
  · rw [← choice]
    exact last

theorem after_probe {value : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .probe) s)
    (ctx : Context work s)
    (arg : s.readReg64 (.gpr 0) = value) :
    let t := hasSlotState initial.pc value (keepSlotState initial.pc s)
    Replay initial.pc (continuation initial) s (keepSlotTrace initial.pc ++ hasSlotTrace initial.pc) t ∧
    Cursor initial (if value = 0#64 then entrySite .allocate else entrySite .send) t ∧ Continued work s t ∧
    t.readReg64 (.gpr 21) = value := by
  obtain ⟨a,held⟩ := keepSlot_run entry pc
  obtain ⟨b,last⟩ := hasSlot_run entry held arg
  have choice : hasSlotTarget value = (if value = 0#64 then entrySite .allocate else entrySite .send) := by
    by_cases h : value = 0#64
    · rw [h]; rfl
    · simp only [hasSlotTarget,hasSlotJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨a.append b,?_,⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩, arg⟩
  · rw [← choice]
    exact last

end Discv5.OnMessagePacket.ARM64
