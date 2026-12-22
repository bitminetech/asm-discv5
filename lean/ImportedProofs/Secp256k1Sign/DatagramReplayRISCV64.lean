import ImportedProofs.Secp256k1Sign.DatagramLocalRISCV64
import ImportedProofs.Secp256k1Sign.RecordEpilogueRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary ending linear_execution StepOp checkedOp AccessReady)
open Discv5.Reseed.RISCV64 (step_preserves_permission dataTrace)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 14000000

variable {l : LinkLayout}

theorem Installed.after {base : Addr} {s : CPU} (loaded : Installed l base s)
    {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (step : VirtualLocalAt l base s site op) :
    Installed l base (op.step s) := by
  apply loaded.retained (fun p => (op.permissions s p).symm)
  intro j hj
  have x := loaded.executable j hj
  exact Crypto.ARM64.Imported.read8_of_cell _
    (op.protected_cell s _ (List.all_eq_true.mpr step.data) (by simp [x]))

theorem Installed.single {base : Addr} {s : CPU} {site : Site} {op : StepOp}
    (loader : Installed l base s) (mem : site ∈ sites l)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (projection : aesInstruction (site.encoding.width,site.instr) = some op)
    (allowed : AccessReady s op) : VirtualLocalAt l base s site op := by
  obtain ⟨aligned,fetch,bits⟩ := loader.instructions site mem
  have supported := List.all_eq_true.mp (supported l) site mem
  simp only [checkedOp,projection,Bool.and_eq_true,beq_iff_eq] at supported
  have bounds := site_fetch_bytes l site mem
  have same : ({s with pc := base + BitVec.ofNat 64 site.offset} : CPU) = s := by rw [← pc]
  refine ⟨mem,pc,projection,pc ▸ aligned,same ▸ fetch,by rw [pc];exact bits,supported.2,supported.1,?_⟩
  have front : (Access.fetch s.pc op.width).permitted s.mem = true := by
    simp only [Access.permitted,Bool.and_eq_true,beq_iff_eq]
    refine ⟨pc ▸ aligned,(allPerm_true_iff s.mem (·.x) s.pc op.width).mpr ?_⟩
    intro j fit
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact loader.executable _ (by omega)
  intro a h
  rcases allowed with only | ⟨rest,more,perms⟩
  · rw [only,List.mem_singleton] at h
    exact h.symm ▸ front
  rw [more,List.mem_cons] at h
  exact h.elim (fun eq => eq.symm ▸ front) (perms _)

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

theorem Segment.aligned (b : Segment) (l : LinkLayout) :
    ending (offset b.part) (block l b.part) b.ops = true := by
  cases b <;> cases l <;> decide +kernel

theorem Segment.execution (b : Segment) {base : Addr} {s : CPU}
    (loaded : Installed l base s) (start : s.pc = base + BitVec.ofNat 64 (offset b.part))
    (allowed : ∀ a ∈ b.operands s, a.permitted s.mem = true) :
    LogicalLocalPath l base s (block l b.part) (b.ops.foldl (fun q i => i.step q) s) :=
  ending_path loaded start (fun _ => block_inside l b.part) (b.scalar l).1 (b.aligned l)
    (by rw [b.data]; exact allowed)

end Discv5.OnDatagram.RISCV64
