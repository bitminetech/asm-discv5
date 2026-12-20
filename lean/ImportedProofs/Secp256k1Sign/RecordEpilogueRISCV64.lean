import Proofs.Discv5IDVerifyRISCV64Read
import ImportedProofs.Discv5ReseedRISCV64.Eager
import ImportedProofs.Secp256k1Sign.RecordRestoreRISCV64

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.IDSign.RISCV64 (linear)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def ending : Nat → List Site → List Instruction → Bool
  | _, [], [] => true
  | off, site :: rest, i :: tail =>
    off == site.offset && (rest.isEmpty || linear i.op) && ending (off + i.bytes) rest tail
  | _, _, _ => false

theorem ending_path {linked : LinkLayout} {s : CPU} {off : Nat}
    {block : List Site} {ops : List Instruction}
    (loaded : CallerCode linked s) (start : s.pc = linkedAddress linked + BitVec.ofNat 64 off)
    (included : ∀ site ∈ block, site ∈ sites linked)
    (projected : block.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (aligned : ending off block ops = true)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s block
      (ops.foldl (fun q i => i.step q) s) := by
  induction block generalizing s off ops with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => contradiction
  | cons site rest ih =>
    cases ops with
    | nil => contradiction
    | cons i tail =>
      simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at projected
      simp only [ending, Bool.and_eq_true, beq_iff_eq] at aligned
      have step := loaded.scalar (included site (by simp)) (aligned.1.1 ▸ start) projected.1
        (fun a mem => allowed a (List.mem_append_left _ mem))
      have linearOrLast := Bool.or_eq_true_iff.mp aligned.1.2
      rcases linearOrLast with last | linear
      · have empty : rest = [] := List.isEmpty_iff.mp last
        subst rest
        cases tail with
        | nil => exact .cons step (.nil _)
        | cons => have bad := projected.2; contradiction
      have pc : (i.step s).pc = linkedAddress linked + BitVec.ofNat 64 (off + i.bytes) := by
        rw [linear_execution s i linear, start, BitVec.add_assoc, BitVec.ofNat_add]
      have code : CallerCode linked (i.step s) := loaded.after step
      have next := ih code pc (fun x h => included x (List.mem_cons_of_mem _ h)) projected.2 aligned.2
        (fun a mem => step_preserves_permission i s a (allowed a (List.mem_append_right _ mem)))
      exact .cons step next

def exitBlock (l : LinkLayout) := (sites l).drop 79

theorem exit_ending (l : LinkLayout) : ending 0xfa (exitBlock l) exitOps = true := by
  cases l <;> decide +kernel

def exitSlots : List Nat := [0,1,2,3,4,5,6,7,8,11,12]

theorem exit_data (s : CPU) : Reseed.RISCV64.dataTrace exitOps s =
    exitSlots.map (fun i => Access.read (s.reg 2 + BitVec.ofNat 64 (i * 8)) .double) := by
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace,exitOps,exitSlots,savedRegs,
    Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg]

theorem exit_path {l : LinkLayout} {s : CPU} (code : CallerCode l s)
    (pc : s.pc = linkedAddress l + 0xfa)
    (stack : ∀ i ∈ exitSlots, (Access.read (s.reg 2 + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true) :
    LogicalLocalPath l (linkedAddress l) s (exitBlock l) (exitState s) := by
  apply ending_path (ops := exitOps) code (off := 0xfa) pc
    (fun _ h => List.mem_of_mem_drop h) (exit_ops l) (exit_ending l)
  intro a member
  rw [exit_data,List.mem_map] at member
  obtain ⟨i,hi,rfl⟩ := member
  exact stack i hi

theorem exit_public {s t : CPU} (l : LinkLayout) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    wrapperObservations s (exitBlock l) = wrapperObservations t (exitBlock l) := by
  have widths : (exitBlock l).map (·.encoding.width) = exitOps.map (·.bytes) := by
    cases l <;> rfl
  unfold exitBlock
  rw [scalar_observations s (exit_ops l) widths,scalar_observations t (exit_ops l) widths]
  simp (config := {decide := true}) [CPU.reg] at sp
  simp (config := {decide := true}) [scalarTrace,exitOps,savedRegs,Instruction.step,
    Op.accesses,CPU.advance,CPU.put,CPU.reg,pc,sp]

open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Copy.RISCV64 (Placement)

theorem ExitPoint.scheduled {layout : TranslatedMemory} {p : Placement} {l : LinkLayout}
    {s v : CPU} {entered m : RegisterMachine} {x : Input} {sk : Vector UInt8 32}
    (point : ExitPoint l (statePtr s) (workPtr s) x sk s.mem v)
    (ready : Ready layout p l s entered v m)
    (os : LoopPlatform layout p l (statePtr s) (workPtr s) s entered)
    (stack : ∀ i ∈ exitSlots, (Access.read (frameSP s + BitVec.ofNat 64 (i * 8)) .double).permitted s.mem = true)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) (kept : Saved s v)
    (plan : Policy layout p) (tick : Nat) :
    ∃ out, Segment layout p l plan tick v (exitBlock l) m out ∧ NativeEffects m out ∧
      Ready layout p l s entered (exitState v) out ∧ WrapperReturnABI s (exitState v) ∧
      EndResult s.mem (exitState v).mem (statePtr s) ((exitState v).reg 10) x sk := by
  have sp : v.reg 2 = frameSP s := by
    have h := point.stack
    rw [workPtr] at h
    bv_omega
  have allowed : ∀ i ∈ exitSlots,
      (Access.read (v.reg 2 + BitVec.ofNat 64 (i * 8)) .double).permitted v.mem = true := by
    intro i hi
    have access := stack i hi
    rw [sp]
    refine IDVerify.RISCV64.restore_read_with_permissions (fun _ _ => ready.perms _) ?_ access
    intro j hj eager
    have before : Reseed.RISCV64.KeepsEager s.mem (openedState s).mem :=
      Reseed.RISCV64.run_eager prefixOps (afterLui s)
    have good := before _ eager
    change j < 8 at hj
    have limit : ∀ k ∈ exitSlots, k < 13 := by decide +kernel
    have cells := kept.frame (i * 8 + j) (by have := limit _ hi;omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at cells
    simpa only [Arm64.Memory.isLazyFree,cells] using good
  have path := exit_path ready.caller point.pc allowed
  obtain ⟨out,run,last,eff⟩ := ready.linear os path (exit_effect v).memory _ (window_length plan tick _)
  exact ⟨out,run,eff,last,point.restore even kept⟩
end Discv5.RecordBuild.RISCV64
