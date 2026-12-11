import ImportedProofs.Discv5HashRISCV64.Dispatch
import Proofs.Discv5BucketRISCV64Restore
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access saveIndex restoreValue destination)

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

def restorePC (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (72 + 2 * i)
def restoreSite (linked : LinkedImage) (i : Nat) (_ : i < 13) : Site := siteAt linked ⟨31 + i, by omega⟩

theorem restore_shape (linked : LinkedImage) (i : Nat) (fit : i < 13) :
    let site := restoreSite linked i fit
    site.offset = 72 + 2 * i ∧ site.encoding.width = 2 ∧
      site.scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    cases linked <;> exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => omega

private theorem restore_write (s : Machine) (i : Nat) (v : Address) (fit : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem restore_nextPC (i : Nat) (fit : i < 13) : Register.nextPC ≠ Discv5.Bucket.RISCV64.destination i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => omega

theorem replay_restore {linked : LinkedImage} {s : Machine} {base value : Address}
    (i : Nat) (fit : i < 13) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (restorePC base i))
    (grant : let ready := put s .nextPC (restorePC base (i + 1))
      (vmem_read (.Regidx 2) ((BitVec.ofNat 12 (8 * i)).signExtend 64) 8 (.Load .Data) false false false).run ready =
        .ok (.Ok value) ready) :
    let ready := put s .nextPC (restorePC base (i + 1))
    LocalReplay linked base s [observeSite base s (restoreSite linked i fit)]
      (put (restoreValue ready i value) .PC (restorePC base (i + 1))) := by
  intro ready
  let site := restoreSite linked i fit
  obtain ⟨offset, width, shape⟩ := restore_shape linked i fit
  have here : sitePC base site = restorePC base i := by rw [sitePC, offset, restorePC]
  have there : fallingPC base site = restorePC base (i + 1) := by
    rw [fallingPC, here, width, restorePC, BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold restorePC
    congr 2
  have readyEq : readyState s base site = ready := by rw [readyState, there]
  have writes := restore_write ready i value fit
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) (restoreValue ready i value) := by
    rw [readyEq, shape]
    exact Discv5.Bucket.RISCV64.execute_stack_load (BitVec.ofNat 12 (8 * i)) _ value grant writes
  have different := restore_nextPC i fit
  have next : (restoreValue ready i value).regs.get? .nextPC = some (restorePC base (i + 1)) :=
    (read_put_other _ _ _ _ different).trans (read_put _ _ _)
  exact local_step (site_mem linked ⟨31 + i, by omega⟩) rights (here.symm ▸ pc) executed next

theorem replay_release {linked : LinkedImage} {s : Machine} {base sp : Address}
    (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some (base + 98#64))
    (stack : s.regs.get? .x2 = some (sp - 448#64)) :
    LocalReplay linked base s [observeSite base s (siteAt linked 44)]
      (put (put (put s .nextPC (base + 100#64)) .x2 sp) .PC (base + 100#64)) := by
  let site := siteAt linked 44
  let ready := put s .nextPC (base + 100#64)
  have here : sitePC base site = base + 98#64 := by cases linked <;> rfl
  have there : fallingPC base site = base + 100#64 := by
    have width : site.encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, here, width, BitVec.add_assoc]; rfl
  have shape : site.scalar = .ITYPE (448, .Regidx 2, .Regidx 2, .ADDI) := by cases linked <;> rfl
  have readyEq : readyState s base site = ready := by rw [readyState, there]
  have stackReady : ready.regs.get? .x2 = some (sp - 448#64) :=
    (read_put_other _ _ _ _ (by decide)).trans stack
  have read : (rX_bits (.Regidx 2)).run ready = .ok (sp - 448#64) ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x2 _ stackReady]
  have write : (wX_bits (.Regidx 2) (sp - 448#64 + (448 : BitVec 12).signExtend 64)).run ready =
      .ok () (put ready .x2 sp) := by
    have eq : sp - 448#64 + (448 : BitVec 12).signExtend 64 = sp := by
      change sp - 448#64 + 448#64 = sp
      exact BitVec.sub_add_cancel _ _
    rw [eq]
    rfl
  have next : (put ready .x2 sp).regs.get? .nextPC = some (fallingPC base site) := by
    rw [there]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have replay := addi_step (site_mem linked 44) rights (here.symm ▸ pc) _ _ _ shape
    (readyEq.symm ▸ read) (readyEq.symm ▸ write) next
  rwa [there] at replay

theorem replay_return {linked : LinkedImage} {s : Machine} {base link : Address}
    (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some (base + 100#64))
    (ra : s.regs.get? .x1 = some link) (aligned : Sail.BitVec.access link 0 = 0#1)
    (profile : let ready := put s .nextPC (base + 102#64);
      (currentlyEnabled .Ext_Zca).run ready = .ok true ready ∧
      (currentlyEnabled .Ext_Zicfilp).run ready = .ok false ready) :
    LocalReplay linked base s [observeSite base s (siteAt linked 45)] (put (put s .nextPC link) .PC link) := by
  let site := siteAt linked 45
  let ready := put s .nextPC (base + 102#64)
  have here : sitePC base site = base + 100#64 := by cases linked <;> rfl
  have there : fallingPC base site = base + 102#64 := by
    have width : site.encoding.width = 2 := by cases linked <;> rfl
    rw [fallingPC, here, width, BitVec.add_assoc]; rfl
  have shape : site.scalar = .JALR (0, .Regidx 1, .Regidx 0) := by cases linked <;> rfl
  have native := run_link_return ready link (base + 102#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned profile.1 profile.2
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) (put s .nextPC link) := by
    rw [shape, readyState, there]
    simpa only [ready, Discv5.Bucket.RISCV64.put_replace] using native
  exact local_step (site_mem linked 45) rights (here.symm ▸ pc) executed (read_put _ _ _)

end Discv5.Hash.RISCV64
