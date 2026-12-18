import Proofs.Discv5DeriveKeysRISCV64LocalGrants

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

open Crypto.ARM64.Imported (read8_of_cell)

structure Wrapper (layout : LinkLayout) (s : CPU) : Prop extends Resources layout s where
  image : Installed layout s.pc s.mem
  apart : ∀ p, (s.mem.perm p).x = true → ¬ (stack s).Contains p
  targets : ∀ edge : Edge, Sail.BitVec.access (s.pc + edge.targetOffset layout) 0 = 0#1

theorem Wrapper.loaded (w : Wrapper layout s)
    (step : AccessFrame s.mem t.mem)
    (outside : ∀ p, ¬ (stack s).Contains p → t.mem.cells p = s.mem.cells p) :
    Installed layout s.pc t.mem :=
  w.image.keep step.perm (fun p exec => read8_of_cell _ (outside p (w.apart p exec)))

theorem Wrapper.entryPath (w : Wrapper layout s) :
    LogicalLocalPath layout s.pc s (entryPrefix layout) (opening s) :=
  (entry_block layout).path w.image (by simp) w.grants.entryData

theorem Wrapper.setupPath (w : Wrapper layout s) (h : Active s t) (b : Setup)
    (pc : t.pc = s.pc + BitVec.ofNat 64 b.offset) :
    LogicalLocalPath layout s.pc t (b.block layout) (b.prepare t) :=
  (b.segment layout).path (w.loaded h.progress h.outside) pc (w.grants.setupData b h)

theorem Wrapper.testPath (w : Wrapper layout s) {events} (call : AtReturn layout s t events) :
    LogicalLocalPath layout s.pc t (testSites layout) (checkStatus.step t) := by
  have r := w.toAdmitted.resume call
  apply (test_block layout).path (w.loaded (w.opened.progress call) r.outside) r.pc
  intro a hit
  exact (List.not_mem_nil hit).elim

theorem Wrapper.acceptPath (w : Wrapper layout s) {events} (call : AtReturn layout s t events)
    (ok : ecdhStatus (inputs s) = 0) :
    LogicalLocalPath layout s.pc t (testSites layout) (statusRoute t) := by
  rw [statusRoute, if_pos (show t.reg 10 = 0#64 from (w.toAdmitted.resume call).accepted.mpr ok)]
  exact w.testPath call

theorem Wrapper.rejectPath (w : Wrapper layout s) {events} (call : AtReturn layout s t events)
    (bad : ecdhStatus (inputs s) ≠ 0) :
    LogicalLocalPath layout s.pc (checkStatus.step t) (invalidSites layout) (statusRoute t) := by
  have r := w.toAdmitted.resume call
  have nz : t.reg 10 ≠ 0#64 := mt r.accepted.mp bad
  have pc : (checkStatus.step t).pc = s.pc + 300#64 := by
    rw [branch_effect, if_neg nz]
    change t.pc + 224#64 = _
    rw [r.pc, BitVec.add_assoc]; rfl
  have image := (w.testPath call).preserve.2 (w.loaded (w.opened.progress call) r.outside)
  rw [statusRoute, if_neg nz]
  apply (invalid_block layout).path image pc
  intro a hit
  exact (List.not_mem_nil hit).elim

theorem Wrapper.rejectExit (w : Wrapper layout s) {events} (call : AtReturn layout s t events)
    (bad : ecdhStatus (inputs s) ≠ 0) :
    LogicalLocalPath layout s.pc (statusRoute t) (exitSuffix layout) (rejection t) := by
  have r := w.toAdmitted.resume call
  have ready := (w.toAdmitted.reject call bad).1
  have same : (statusRoute t).mem = t.mem := by rw [status_effect]; split <;> rfl
  have progress : AccessFrame s.mem (statusRoute t).mem := by rw [same]; exact w.opened.progress call
  apply (exit_block layout).path _ ready.pc (w.grants.exitData progress ready)
  rw [same]
  exact w.loaded (w.opened.progress call) r.outside

end Discv5.DeriveKeys.RISCV64
