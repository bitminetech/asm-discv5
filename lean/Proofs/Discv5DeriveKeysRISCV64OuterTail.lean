import Proofs.Discv5DeriveKeysRISCV64Outer

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

theorem LogicalLocalPath.progress {block : List Site}
    (path : LogicalLocalPath layout base s block t) : AccessFrame s.mem t.mem := by
  refine ⟨fun p => (path.preserve.1 p).symm, ?_⟩
  intro p read
  induction path with
  | nil => exact read
  | @cons s out site tail op atSite _ ih =>
    apply ih
    have grant : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using read
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using
      step_preserves_permission ⟨op, site.encoding.width⟩ s _ grant

variable {h : Resources layout s} {w : Wrapper layout s}

theorem Success.finalPC (p : Success h t) : p.final.pc = s.pc + 264#64 := by
  have site := p.expandReady.dispatch h.geometry layout
  exact (site.resume h.geometry p.expandRun.result p.expandRun.run
    (h.hash.shaAt site.outside site.progress) p.expandRun.safe).2

theorem Wrapper.publishPath (w : Wrapper layout s) (p : Success w.toResources t) :
    LogicalLocalPath layout s.pc p.final (publishSites layout) (written p.final) :=
  (publish_block layout).path (w.loaded p.active.progress p.active.outside) p.finalPC
    (w.grants.publishData p.active)

theorem Wrapper.jumpPath (w : Wrapper layout s) (p : Success w.toResources t) :
    LogicalLocalPath layout s.pc (written p.final) (jumpSites layout) (successTail p.final) := by
  have image := (w.publishPath p).preserve.2 (w.loaded p.active.progress p.active.outside)
  have pc : (written p.final).pc = s.pc + 298#64 := by
    rw [p.published.pc, p.finalPC, BitVec.add_assoc]; rfl
  apply (jump_block layout).path image pc
  intro a hit
  exact (List.not_mem_nil hit).elim

theorem Wrapper.finishPath (w : Wrapper layout s) (p : Success w.toResources t) :
    LogicalLocalPath layout s.pc (successTail p.final) (exitSuffix layout)
      (exitState (successTail p.final)) := by
  have put := w.publishPath p
  have skip := w.jumpPath p
  have image := skip.preserve.2 (put.preserve.2 (w.loaded p.active.progress p.active.outside))
  have progress := (p.active.progress.trans put.progress).trans skip.progress
  exact (exit_block layout).path image p.leaving.pc (w.grants.exitData progress p.leaving)

end Discv5.DeriveKeys.RISCV64
