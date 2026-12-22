import Proofs.Discv5DeriveKeysRISCV64CopyHost

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion input output pointer sourcePointer
  outputBacking trace_pcs)
open Discv5.Reseed.RISCV64 (CopyPeerAuthority applyHistory scheduledCopy actualCopyTrace
  copyObservation_safe)
variable {piece : Piece} {p : Placement} {ev : List Discv5.Copy.RISCV64.Access}

open private location from Proofs.Discv5DeriveKeysRISCV64CopyHost

theorem CopyRun.scheduled (call : CopyRun piece w.initial s t w.memory p m out ev)
    (live : Live w m s) (grant : CopyAccess w p m)
    (env : w.Environment) (tick : Nat) :
    ∃ n, Run env tick m (.copy ev) n ∧ Live w n t := by
  have sys : SystemRegistersAgree m out := by
    intro r system
    apply call.kept.protectedRegisters
    cases r <;> first | rfl | exact False.elim (system.1 rfl) |
      exact False.elim (system.2.1 rfl) | cases system.2.2
  have frame : RAMFrame w.ordinary m out := by
    obtain ⟨preserved,ram⟩ := (_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ call.entry call.run).2.2.2
    exact ⟨fun a outside => preserved _ (fun inside => outside (grant.writes a inside)),ram.present⟩
  have view := live.after call.native sys (fun a => (call.progress.perm a).symm) frame
  have path := scheduledCopy call.entry call.run grant.authority (window env tick ev.length)
    (window_length ..)
  refine ⟨_, .move live.system path ?_ ?_ path.nativeEffects, view.history _⟩
  · intro e hit eq
    rw [actualCopyTrace call.entry call.run] at hit
    obtain ⟨i, bound, located⟩ := trace_pcs hit
    apply w.continuation
    rw [← eq, located]
    exact grant.code _ (location call.entry.imageFit bound)
  · intro a hit
    have granted := copyObservation_safe call.entry call.run a hit
    cases a with
    | fetch pc width => exact fun i fit => grant.code _ (granted.1 i fit)
    | read addr width =>
      obtain ⟨rfl, inside, _⟩ := granted
      intro i fit
      have zero : i = 0 := by change i < 1 at fit; omega
      simpa [zero] using grant.source addr inside
    | write addr width =>
      obtain ⟨rfl, inside, _⟩ := granted
      intro i fit
      have zero : i = 0 := by change i < 1 at fit; omega
      simpa [zero] using grant.destination addr inside


end Discv5.DeriveKeys.RISCV64
