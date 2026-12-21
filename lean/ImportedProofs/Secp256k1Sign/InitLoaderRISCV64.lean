import ImportedProofs.Secp256k1Sign.InitLocalRISCV64

namespace Discv5.Init.RISCV64

open Discv5.RecordBuild.RISCV64 (StepOp checkedOp AccessReady Follows execute projectAt expectedAt)

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Reseed.RISCV64 (WrapperFetchPermission SamePermission step_preserves_permission)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {l : LinkLayout}

theorem Installed.after {base : Addr} {s : CPU} (loaded : Installed l base s)
    {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (step : VirtualLocalAt l base s site op) :
    Installed l base (op.step s) := by
  apply loaded.retained (fun p => (op.permissions s p).symm)
  intro j hj
  let p := base + BitVec.ofNat 64 j
  have x : (s.mem.perm p).x = true := loaded.executable _ hj
  exact Crypto.ARM64.Imported.read8_of_cell p
    (op.protected_cell s p (List.all_eq_true.mpr step.data) (by simp [x]))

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

theorem follow_path {base : Addr} {s : CPU} {block : List Site} {ops : List (Nat × StepOp)}
    (loader : Installed l base s) (inc : ∀ site ∈ block, site ∈ sites l)
    (decoded : block.map projectAt = ops.map expectedAt)
    (ready : Follows base ops s) :
    LogicalLocalPath l base s block (execute ops s) := by
  induction block generalizing ops s with
  | nil =>
    cases ops with
    | nil => exact .nil _
    | cons => contradiction
  | cons site tail ih =>
    cases ops with
    | nil => contradiction
    | cons pair rest =>
      rcases pair with ⟨off,op⟩
      simp only [List.map_cons,List.cons.injEq,projectAt,expectedAt,Prod.mk.injEq] at decoded
      obtain ⟨pc,ok,next⟩ := ready
      have step := loader.single (inc _ (by simp)) (decoded.1.1.symm ▸ pc) decoded.1.2 ok
      exact .cons step (ih (loader.after step) (fun _ h => inc _ (List.mem_cons_of_mem _ h))
        decoded.2 next)

end Discv5.Init.RISCV64
