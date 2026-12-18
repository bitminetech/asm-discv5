import ImportedProofs.Discv5OnMessagePacket.RISCV64Refresh

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

structure Continued (work : Address) (s t : Machine) : Prop where
  context : Context work t
  memory : t.mem = s.mem
  stack : t.regs.get? .x2 = s.regs.get? .x2
  kept : Kept s t

variable {p : Placement} {base stop : Address} {s : Machine} {work slot : Address}

theorem after_session {value : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base (resumeSite .session)))
    (ctx : Context work s)
    (arg : s.regs.get? .x10 = some (value)) :
    let t := noSessionState base value s
    BodyReplay base stop s (noSessionTrace base) t ∧
    t.regs.get? .PC = some (sitePC base (if value = 0#64 then entrySite .probe else entrySite .decrypt)) ∧ Continued work s t ∧
    t.regs.get? .x10 = some (value) := by
  obtain ⟨b,last⟩ := noSession_run region pc arg
  have choice : noSessionTarget value = (if value = 0#64 then entrySite .probe else entrySite .decrypt) := by
    by_cases h : value = 0#64
    · rw [h]; rfl
    · simp only [noSessionTarget,noSessionJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨b,?_,⟨⟨?_,?_,?_⟩,rfl,?_,last⟩,?_⟩
  · rw [← choice]
    exact read_put _ _ _
  all_goals
    simp (disch := decide) only [noSessionState,branchState,read_put_other]
    all_goals first | exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | exact arg

theorem after_decrypt {status : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base (resumeSite .decrypt)))
    (ctx : Context work s) (saved : s.regs.get? .x19 = some (slot))
    (arg : s.regs.get? .x10 = some (status)) :
    let t := badTagState base status s
    BodyReplay base stop s (badTagTrace base) t ∧
    t.regs.get? .PC = some (sitePC base (if status = 0#64 then 32 else entrySite .probe)) ∧ Continued work s t ∧
    t.regs.get? .x19 = some (slot) := by
  obtain ⟨b,last⟩ := badTag_run region pc arg
  have choice : badTagTarget status = (if status = 0#64 then 32 else entrySite .probe) := by
    by_cases h : status = 0#64
    · rw [h]; rfl
    · simp only [badTagTarget,badTagJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨b,?_,⟨⟨?_,?_,?_⟩,rfl,?_,last⟩,?_⟩
  · rw [← choice]
    exact read_put _ _ _
  all_goals
    simp (disch := decide) only [badTagState,branchState,read_put_other]
    all_goals first | exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | exact saved

theorem after_probe {value : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base (resumeSite .probe)))
    (ctx : Context work s)
    (arg : s.regs.get? .x10 = some (value)) :
    let t := hasSlotState base value (keepSlotState base value s)
    BodyReplay base stop s (keepSlotTrace base ++ hasSlotTrace base) t ∧
    t.regs.get? .PC = some (sitePC base (if value = 0#64 then entrySite .allocate else entrySite .send)) ∧ Continued work s t ∧
    t.regs.get? .x19 = some (value) := by
  obtain ⟨a,held⟩ := keepSlot_run region pc arg
  let u := keepSlotState base value s
  have next : ∀ t, Kept u t → t.mem = u.mem → Ready p t base stop :=
    fun t k same => region t (held.trans k) same
  obtain ⟨b,last⟩ := hasSlot_run (v := value) next (read_put _ _ _)
    (advance_here _ _ _ _ (by decide))
  have choice : hasSlotTarget value = (if value = 0#64 then entrySite .allocate else entrySite .send) := by
    by_cases h : value = 0#64
    · rw [h]; rfl
    · simp only [hasSlotTarget,hasSlotJump,beq_eq_false_iff_ne.mpr h,if_neg h]
      rfl
  refine ⟨a.append b,?_,⟨⟨?_,?_,?_⟩,rfl,?_,held.trans last⟩,?_⟩
  · rw [← choice]
    exact read_put _ _ _
  all_goals
    simp (disch := decide) only [hasSlotState,branchState,read_put_other,keepSlotState,advance_other,advance_here]
    all_goals first | exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | exact rfl

end Discv5.OnMessagePacket.RISCV64
