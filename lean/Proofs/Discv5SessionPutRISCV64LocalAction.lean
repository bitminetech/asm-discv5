import Proofs.Discv5SessionPutRISCV64SailFrame

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)

def LocalAction {E A : Type} (p : Placement) (initial : Machine) (base : Address)
    (action : EStateM E Machine A) : Prop :=
  ∀ s a t, ObserveFrame p initial s → action.run s = .ok a t →
    ObserveFrame p initial t ∧ (∀ phys value, Peer p initial base phys →
      action.run (patchRAM s phys value) = .ok a (patchRAM t phys value))

theorem local_register_action {E A : Type} {action : EStateM E Machine A} {p initial base}
    (frame : FramedAction action) (commute : PatchCommuting action) :
    LocalAction p initial base action :=
  fun _ _ _ previous effect => ⟨(frame _ _ _ effect).observe previous,
    fun phys value _ => patch_execution commute effect phys value⟩

theorem local_bind {E A B : Type} {p : Placement} {initial : Machine} {base : Address}
    {action : EStateM E Machine A} {continuation : A → EStateM E Machine B}
    (first : LocalAction p initial base action)
    (second : ∀ a, LocalAction p initial base (continuation a)) :
    LocalAction p initial base (action >>= continuation) := by
  intro s a t initialFrame run
  obtain ⟨x, u, originalFirst, originalSecond⟩ := run_bind_success run
  obtain ⟨midFrame, patchFirst⟩ := first _ _ _ initialFrame originalFirst
  obtain ⟨finalFrame, patchSecond⟩ := second _ _ _ _ midFrame originalSecond
  refine ⟨finalFrame, ?_⟩
  intro phys value peer
  have bind (m : Machine) : (action >>= continuation).run m =
      match action.run m with
      | .ok a u => (continuation a).run u
      | .error err u => .error err u := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases action m <;> rfl
  rw [bind, patchFirst _ _ peer]
  exact patchSecond _ _ peer

theorem local_pure {E A : Type} {p initial base} (a : A) :
    LocalAction p initial base (pure a : EStateM E Machine A) :=
  local_register_action (framed_pure a) (commuting_pure a)

theorem local_read_x {p initial base} (r : regidx) :
    LocalAction p initial base (rX_bits r) :=
  local_register_action (framed_read_x r) (commuting_read_x r)

theorem local_write_x {p initial base} (r : BitVec 5) (value : Address)
    (allowed : gprWriteAllowed r = true) : LocalAction p initial base (wX_bits (.Regidx r) value) :=
  local_register_action (framed_write_x r value allowed) (commuting_write_x _ _)

theorem local_read {p initial base} (r : Register) :
    LocalAction p initial base (readReg r : SailM (RegisterType r)) :=
  local_register_action (framed_read r) (commuting_read r)

private theorem jump_failed (s : Machine) (target : Address)
    (aligned : Sail.BitVec.access target 0 ≠ 0#1) :
    ∃ err state, (jump_to target).run s = .error err state := by
  have lift_sail {α β : Type} (a : SailM α) : (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have h : (Sail.BitVec.access target 0 == 0#1) = false := by simpa only [beq_eq_false_iff_ne] using aligned
  simp only [jump_to, ext_control_check_pc, h, PreSail.assert, SailME.run, PreSail.PreSailME.run,
    liftM, lift_sail, Bool.false_eq_true, if_false, ExceptT.run_bind, ExceptT.run_pure,
    ExceptT.run_lift, run_map, run_bind, run_pure]
  exact ⟨_, _, rfl⟩

theorem local_jump {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (target : Address) :
    LocalAction p initial base (jump_to target) := by
  intro s a t frame run
  by_cases aligned : Sail.BitVec.access target 0 = 0#1
  · have executed := permit_jump s target aligned (entry.platform.profile _ frame.1.1).1
    rw [executed] at run
    cases run
    refine ⟨frame.put .nextPC _ rfl, ?_⟩
    intro phys value peer
    have patchedEntry := patch_entry entry peer value
    exact permit_jump _ target aligned (patchedEntry.platform.profile _ (frame.patch_peer entry peer value).1.1).1
  · obtain ⟨_, _, failed⟩ := jump_failed s target aligned
    rw [failed] at run
    cases run

theorem local_branch {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (imm : BitVec 13) (rs rt : regidx) (op : bop) :
    LocalAction p initial base (execute_BTYPE imm rs rt op) := by
  cases op <;> unfold execute_BTYPE
  all_goals
    apply local_bind
    · apply local_bind (local_read_x _)
      intro left
      apply local_bind (local_read_x _)
      intro right
      exact local_pure _
    · intro taken
      cases taken with
      | false => exact local_pure _
      | true =>
        apply local_bind (local_read .PC)
        intro pc
        exact local_jump entry _

theorem local_jal {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (imm : BitVec 21) (rd : BitVec 5)
    (allowed : gprWriteAllowed rd = true) :
    LocalAction p initial base (execute_JAL imm (.Regidx rd)) := by
  unfold execute_JAL get_next_pc
  apply local_bind (local_read .nextPC)
  intro addr
  apply local_bind (local_read .PC)
  intro pc
  apply local_bind (local_jump entry _)
  intro result
  cases result
  all_goals first
    | exact local_pure _
    | (rename_i success; cases success; exact local_bind (local_write_x _ _ allowed) (fun _ => local_pure _))

private theorem local_elp {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (rs : regidx) :
    LocalAction p initial base (update_elp_state rs) := by
  intro s a t frame effect
  have pads := (entry.platform.profile _ frame.1.1).2
  simp only [update_elp_state, run_bind, pads, Bool.false_eq_true, if_false, run_pure] at effect
  cases effect
  refine ⟨frame, ?_⟩
  intro phys value peer
  have patchedEntry := patch_entry entry peer value
  have patchedPads := (patchedEntry.platform.profile _ (frame.patch_peer entry peer value).1.1).2
  simp only [update_elp_state, run_bind, patchedPads, Bool.false_eq_true, if_false, run_pure]

theorem local_jalr {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (imm : BitVec 12) (rs : regidx) (rd : BitVec 5)
    (allowed : gprWriteAllowed rd = true) :
    LocalAction p initial base (execute_JALR imm rs (.Regidx rd)) := by
  unfold execute_JALR get_next_pc
  apply local_bind (local_elp entry _)
  intro _
  apply local_bind (local_read .nextPC)
  intro addr
  apply local_bind (local_read_x rs)
  intro target
  apply local_bind (local_pure _)
  intro effective
  apply local_bind (local_jump entry _)
  intro result
  cases result
  all_goals first
    | exact local_pure _
    | (rename_i success; cases success; exact local_bind (local_write_x _ _ allowed) (fun _ => local_pure _))

end Discv5.SessionPut.RISCV64
