import ImportedProofs.Discv5HashRISCV64.Arguments
import Proofs.Discv5CopyRISCV64RAM

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 1000000

theorem replay_call (linked : LinkedImage) (kind : Target) (s : Machine)
    (rights : FetchRights linked (wrappedAddress linked) s)
    (pc : s.regs.get? .PC = some (callPC linked kind))
    (profile : (currentlyEnabled .Ext_Zca).run (seedPC linked kind s) =
        .ok true (seedPC linked kind s)) :
    LocalReplay linked (wrappedAddress linked) s [observeSite (wrappedAddress linked) s (edge linked kind)]
       (callee linked kind s) := by
  obtain ⟨mapping, loaded, grants⟩ := rights.memory
  have aligned : Sail.BitVec.access (callPC linked kind) 0 = 0#1 := by
    cases linked <;> cases kind <;> rfl
  exact .next (edge linked kind) (member linked kind) pc
    (actual_fetch (member linked kind) loaded pc aligned rights.compressed grants rights.fits rights.aligned)
    (decoded s rights.compressed rights.disabledLandingPads (member linked kind))
    (retire_call linked kind s pc profile) (.done _)

def selectedPC (base selector : Address) : Address :=
  if selector = 0#64 then base + 62#64 else base + 68#64

theorem replay_selector {linked : LinkedImage} {base selector : Address} {s : Machine}
    (rights : FetchRights linked base s) (pc : s.regs.get? .PC = some (base + 58#64))
    (value : s.regs.get? .x18 = some selector)
    (aligned : Sail.BitVec.access (base + 68#64) 0 = 0#1)
    (profile : let ready := put s .nextPC (base + 62#64)
      (currentlyEnabled .Ext_Zca).run ready = .ok true ready) :
    let site := siteAt linked 27
    let ready := put s .nextPC (base + 62#64)
    let target := selectedPC base selector
    LocalReplay linked base s [observeSite base s site]
      (put (if selector = 0#64 then ready else put ready .nextPC target) .PC target) := by
  intro site ready target
  have here : sitePC base site = base + 58#64 := by cases linked <;> rfl
  have there : fallingPC base site = base + 62#64 := by
    rw [fallingPC, here]
    have width : site.encoding.width = 4 := by cases linked <;> rfl
    rw [width, BitVec.add_assoc]; rfl
  have opcode : site.scalar = .BTYPE (10, .Regidx 0, .Regidx 18, .BNE) := by cases linked <;> rfl
  have readyPC : ready.regs.get? .PC = some (base + 58#64) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have selectorReady : Gpr.read ready .x18 = some selector :=
    (read_put_other _ _ _ _ (by decide)).trans value
  have read : (rX_bits (.Regidx 18)).run ready = .ok selector ready := Gpr.run_read ready .x18 selector selectorReady
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have imm : (sign_extend (m := 64) (10 : BitVec 13)) = 10#64 := rfl
  have targetPC : base + 58#64 + 10#64 = base + 68#64 := by rw [BitVec.add_assoc]; rfl
  have branch := Discv5.RISCV64.LinuxRAM.permit_jump ready (base + 68#64) aligned profile
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run (readyState s base site) =
      .ok (.Retire_Success ()) (if selector = 0#64 then ready else put ready .nextPC target) := by
    rw [readyState, there, opcode]
    change (execute_BTYPE 10 (.Regidx 0) (.Regidx 18) .BNE).run ready = _
    simp only [execute_BTYPE, run_bind, read, zero, imm, run_pure, bne_iff_ne]
    by_cases take : selector = 0#64
    · rw [if_neg (not_not_intro take), if_pos take, RETIRE_SUCCESS, run_pure]
    · rw [if_pos take, if_neg take, run_bind, run_read ready .PC _ readyPC]
      change (jump_to (base + 58#64 + 10#64)).run ready = _
      rw [
        targetPC, branch]
      unfold target selectedPC
      rw [if_neg take]
  have next : (if selector = 0#64 then ready else put ready .nextPC target).regs.get? .nextPC =
      some target := by
    by_cases take : selector = 0#64
    · simp only [if_pos take, target, selectedPC, ready]
      exact read_put _ _ _
    · rw [if_neg take]
      exact read_put _ _ _
  exact local_step (site_mem linked 27) rights (here.symm ▸ pc) executed next

end Discv5.Hash.RISCV64
