import ImportedProofs.Secp256k1Sign.StepLocalRISCV64
import ImportedProofs.Secp256k1Sign.RecordEpilogueRISCV64

namespace Discv5.Step.RISCV64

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

variable {base : Addr} {s : CPU} {xs ys : List Operation}

def Ready : List Operation → CPU → Prop
  | [], _ => True
  | i :: tail, s => AccessReady s i ∧ Ready tail (i.step s)

def Fragment (l : LinkLayout) (base : Addr) : CPU → List Operation → Prop
  | _, [] => True
  | s, i :: tail =>
    (∃ site ∈ sites l, s.pc = base + BitVec.ofNat 64 site.offset ∧
      aesInstruction (site.encoding.width,site.instr) = some i) ∧
      Fragment l base (i.step s) tail

theorem Fragment.empty : Fragment l base s [] := trivial

theorem Fragment.append (h : Fragment l base s xs) (k : Fragment l base (execute xs s) ys) :
    Fragment l base s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact k
  | cons i tail ih =>
    rw [List.cons_append,Fragment]
    rw [Fragment] at h
    exact ⟨h.1,ih h.2 k⟩

theorem Fragment.replay (h : Fragment l base s xs) (loaded : Installed l base s)
    (data : Ready xs s) :
    (∃ block, block.length = xs.length ∧ LogicalLocalPath l base s block (execute xs s)) ∧
      Installed l base (execute xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨⟨[],rfl,.nil s⟩,loaded⟩
  | cons i tail ih =>
    rw [Fragment] at h
    rw [Ready] at data
    obtain ⟨⟨site,mem,pc,hit⟩,next⟩ := h
    have a := loaded.single mem pc hit data.1
    obtain ⟨⟨block,count,path⟩,out⟩ := ih next (loaded.after a) data.2
    exact ⟨⟨site :: block,congrArg Nat.succ count,.cons a path⟩,out⟩
end Discv5.Step.RISCV64
