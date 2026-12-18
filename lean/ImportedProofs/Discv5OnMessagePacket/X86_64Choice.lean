import ImportedProofs.Discv5OnMessagePacket.X86_64Refresh

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

structure Continued (work : Address) (s t : Cpu) : Prop where
  context : Context work t
  memory : t.mem = s.mem
  stack : t.regs.rsp = s.regs.rsp

variable {initial s : Cpu} {work slot : Address}

theorem after_session {value : Address}
    (entry : SaveEntry initial)
    (pc : Cursor initial (resumeSite .session) s)
    (ctx : Context work s)
    (arg : s.regs.rax = value)
    (valid : canonical (sitePC initial.rip 29) = true) :
    let t := noSessionState initial.rip value s
    Replay initial.rip (continuation initial) s (noSessionTrace initial.rip) t ∧
    Cursor initial (if value = 0#64 then entrySite .probe else entrySite .decrypt) t ∧ Continued work s t ∧
    t.regs.rax = value := by
  obtain ⟨b,last⟩ := noSession_run entry pc arg valid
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
    (ctx : Context work s) (saved : s.regs.r12 = slot)
    (arg : s.regs.rax = status)
    (valid : canonical (sitePC initial.rip 29) = true) :
    let t := badTagState initial.rip status s
    Replay initial.rip (continuation initial) s (badTagTrace initial.rip) t ∧
    Cursor initial (if status = 0#64 then 23 else entrySite .probe) t ∧ Continued work s t ∧
    t.regs.r12 = slot := by
  obtain ⟨b,last⟩ := badTag_run entry pc arg valid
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
    (arg : s.regs.rax = value)
    (valid : canonical (sitePC initial.rip 46) = true) :
    let t := hasSlotState initial.rip value (keepSlotState initial.rip s)
    Replay initial.rip (continuation initial) s (keepSlotTrace initial.rip ++ hasSlotTrace initial.rip) t ∧
    Cursor initial (if value = 0#64 then entrySite .allocate else entrySite .send) t ∧ Continued work s t ∧
    t.regs.r12 = value := by
  obtain ⟨a,held⟩ := keepSlot_run entry pc
  obtain ⟨b,last⟩ := hasSlot_run entry held arg valid
  have choice : hasSlotTarget value = (if value = 0#64 then entrySite .allocate else entrySite .send) := by
    by_cases h : value = 0#64
    · rw [h]; rfl
    · simp only [hasSlotTarget,hasSlotJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨a.append b,?_,⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,rfl,rfl⟩, arg⟩
  · rw [← choice]
    exact last

end Discv5.OnMessagePacket.X86_64
