import Proofs.Discv5DeriveKeysRISCV64Log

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

open Discv5.Reseed.RISCV64 (WrapperFetchPermission step_keeps_permissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem Live.pc_observed (h : Live w m s) {size : Nat} (positive : 0 < size)
    (exec : s.mem.canExec s.pc size = true) : w.memory.observed s.pc := by
  apply w.covered
  rw [h.rights]
  exact .inr (.inr (by simpa using (allPerm_true_iff s.mem (·.x) s.pc size).mp exec 0 positive))

theorem Live.wrapper_before (h : Live w m s) (exec : WrapperFetchPermission s) :
    m.regs.get? .PC ≠ some (w.initial.reg 1) := by
  apply h.before
  cases eq : Functions.is_aligned_vaddr (.Virtaddr s.pc) 4 with
  | true => exact h.pc_observed (by decide : 0 < 4) (exec.word eq)
  | false => exact h.pc_observed (by decide : 0 < 2) (exec.low eq)

theorem LogicalLocalPath.run {code : List Site}
    (path : LogicalLocalPath layout base s code t) (live : Live w m s)
    (env : w.Environment) (tick : Nat) :
    ∃ n, Run env tick m (.block s code) n ∧ Live w n t := by
  induction path generalizing tick m with
  | nil => exact ⟨_, .nil _ _, live⟩
  | @cons s t site tail op first rest ih =>
    have start := live.peer (env tick)
    have platform := w.platform
    obtain ⟨fetch, data⟩ := platform.ram _ _ start.system start.rights start.frame start.view
    obtain ⟨next, retired, view, stable, frame, effects⟩ := virtual_local first start.view
      (platform.native _ start.system) fetch
      (platform.native _ (start.system.trans (.setNextPC _ _))) (data _)
    have singleton := ScheduledLocal.cons start.view first fetch (data _) retired frame effects (.nil _)
    have step := Run.step (env := env) (tick := tick) start.view (live.wrapper_before first.executable)
      (.wrapper first) retired
      (fun a hit => singleton.within a (by simpa only [List.append_nil] using hit)) effects
    have arrived := start.after view stable (step_keeps_permissions _ _) (frame_widen frame platform.ownsOrdinary)
    obtain ⟨out, later, last⟩ := ih arrived (tick + 1)
    refine ⟨_, ?_, last⟩
    have path := step.append later
    simpa only [Log.block, Log.join, List.length_cons, Nat.add_comm 1, List.append_assoc,
      wrapperObservations, first.projection] using path

theorem Edge.run (edge : Edge) (text : Installed layout base s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (edge.site layout).offset)
    (aligned : Sail.BitVec.access (base + edge.targetOffset layout) 0 = 0#1)
    (live : Live w m s) (env : w.Environment) (tick : Nat) :
    ∃ n, Run env tick m (.branch edge layout base) n ∧ Live w n (edge.entryState layout base s) := by
  obtain ⟨even, exec, bits⟩ := text.atSite (edge.member layout) pc
  obtain ⟨out, ran, view, stable, frame, effects, seen⟩ :=
    edge.scheduled layout base w.platform pc bits live.view live.system live.rights live.frame
      exec even aligned (env tick)
  refine ⟨out, ?_, live.after view stable (fun _ => rfl) frame⟩
  cases ran with
  | cons retired _ rest =>
    cases rest
    exact .step (live.peer (env tick)).view (live.wrapper_before exec)
      (.jump (edge := edge) (layout := layout) pc bits) retired seen effects


end Discv5.DeriveKeys.RISCV64
