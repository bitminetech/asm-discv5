import ImportedProofs.Secp256k1Sign.InitLoaderRISCV64
import ImportedProofs.Secp256k1Sign.InitEventsRISCV64
import ImportedProofs.Secp256k1Sign.RecordEpilogueRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary ending linear_execution scalar_observations
  wrapperObservations scalarTrace)
open Discv5.Reseed.RISCV64 (step_preserves_permission dataTrace)

set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

variable {l : LinkLayout}

theorem ending_path {base : Addr} {s : CPU} {off : Nat}
    {block : List Site} {ops : List Instruction}
    (loaded : Installed l base s) (start : s.pc = base + BitVec.ofNat 64 off)
    (included : ∀ site ∈ block, site ∈ sites l)
    (projected : block.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (aligned : ending off block ops = true)
    (allowed : ∀ a ∈ Reseed.RISCV64.dataTrace ops s, a.permitted s.mem = true) :
    LogicalLocalPath l base s block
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
      have step := loaded.single (included site (by simp)) (aligned.1.1 ▸ start) projected.1
        (Or.inr ⟨i.op.accesses s,rfl,fun a mem => allowed a (List.mem_append_left _ mem)⟩)
      have linearOrLast := Bool.or_eq_true_iff.mp aligned.1.2
      rcases linearOrLast with last | linear
      · have empty : rest = [] := List.isEmpty_iff.mp last
        subst rest
        cases tail with
        | nil => exact .cons step (.nil _)
        | cons => have bad := projected.2; contradiction
      have pc : (i.step s).pc = base + BitVec.ofNat 64 (off + i.bytes) := by
        rw [linear_execution s i linear, start, BitVec.add_assoc, BitVec.ofNat_add]
      have code : Installed l base (i.step s) := loaded.after step
      have next := ih code pc (fun x h => included x (List.mem_cons_of_mem _ h)) projected.2 aligned.2
        (fun a mem => step_preserves_permission i s a (allowed a (List.mem_append_right _ mem)))
      exact .cons step next

theorem LogicalLocalPath.append {base : Addr} {s t u : CPU} {xs ys}
    (x : LogicalLocalPath l base s xs t) (y : LogicalLocalPath l base t ys u) :
    LogicalLocalPath l base s (xs ++ ys) u := by
  induction x with
  | nil => exact y
  | cons step _ ih => exact .cons step (ih y)

theorem LogicalLocalPath.resident {base : Addr} {s t : CPU} {xs}
    (h : LogicalLocalPath l base s xs t) (initial : Installed l base s) :
    Installed l base t ∧ Discv5.Reseed.RISCV64.SamePermission s t := by
  induction h with
  | nil => exact ⟨initial,fun _ => rfl⟩
  | @cons s out site tail op step _ ih =>
    obtain ⟨code,same⟩ := ih (initial.after step)
    exact ⟨code,fun q => (op.permissions s q).symm.trans (same q)⟩

theorem ending_block (l : LinkLayout) (a b : Bool) (r : Block) (valid : standard r) :
    ending (offset r) (block l a b r) (localOps r) = true := by
  cases r with
  | args e => cases e <;> cases l <;> first | contradiction | rfl
  | call => contradiction
  | _ => cases l <;> rfl

theorem common_path {base : Addr} {s : CPU} (a b : Bool) (r : Block)
    (valid : standard r) (loaded : Installed l base s)
    (start : s.pc = base + BitVec.ofNat 64 (offset r))
    (allowed : ∀ op ∈ Reseed.RISCV64.dataTrace (localOps r) s, op.permitted s.mem = true) :
    LogicalLocalPath l base s (block l a b r) (evalArgs (localOps r) s) :=
  ending_path loaded start (fun _ => block_member _ _ _ _)
    (standard_ops l a b r valid).1 (ending_block l a b r valid) allowed

end Discv5.Init.RISCV64
