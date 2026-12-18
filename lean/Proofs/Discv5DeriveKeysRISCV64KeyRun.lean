import Proofs.Discv5DeriveKeysRISCV64WrapperRun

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

open Discv5.Imported.Secp256k1ECDH.RISCV64 (KeyOp Certified)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (only_fetch native_fetch_grants)

theorem Live.observations (h : Live w m s) {event : List Access}
    (pc : ∀ p n, Access.fetch p n ∈ event → p = s.pc)
    (exec : s.mem.canExec s.pc 4 = true)
    (permit : event.all (Access.permitted s.mem) = true) :
    ∀ a ∈ event.flatMap nativeObservation, a.Within w.memory.observed := by
  intro a member
  obtain ⟨b, listed, seen⟩ := List.mem_flatMap.mp member
  cases b with
  | read | write =>
    have eq : a = _ := List.mem_singleton.mp seen
    subst a
    exact h.visible (List.all_eq_true.mp permit _ listed)
  | fetch p width =>
    have eq := pc p width listed
    subst p
    have fetch := (w.platform.ram _ _ h.system h.rights h.frame h.view).1
    cases a with
    | fetch => exact (native_fetch_grants fetch exec width seen).observedBytes
    | read | write =>
      simp only [nativeObservation, fetchGranules] at seen
      split at seen <;> (try split at seen) <;> simp at seen

private theorem key_fetch (op : KeyOp) (s : CPU) :
    ∀ p n, Access.fetch p n ∈ op.accesses s → p = s.pc := by
  intro p n hit
  cases op with
  | core op => exact (only_fetch (op := op) (s := s) hit).1
  | orImmediate => exact (Access.fetch.inj (List.mem_singleton.mp hit)).1

private theorem key_rights (op : KeyOp) (s : CPU) : SamePermission s (op.step s) := by
  cases op with
  | core op => exact fun p => (op.permissions s p).symm
  | orImmediate => exact fun _ => rfl

theorem key_run (path : Certified s xs t) (live : Live w m s) (env : w.Environment)
    (tick : Nat) : ∃ n, Run env tick m (.child xs) n ∧ Live w n t := by
  induction path generalizing m tick with
  | nil => exact ⟨_, .nil _ _, live⟩
  | @cons s t tail op can permit rest ih =>
    have start := live.peer (env tick)
    obtain ⟨fetch, data⟩ := w.platform.ram _ _ start.system start.rights start.frame start.view
    obtain ⟨ast, next, retired, decoded, view, sys, frame, effects⟩ := can.run start.view
      (w.platform.native _ start.system)
      (w.platform.native _ (start.system.trans (.setNextPC _ _))) fetch (data _) permit
    have before := live.before (live.pc_observed (by decide : 0 < 4) can.executable)
    have step := Run.step (env := env) (tick := tick) start.view before (.key op decoded)
      retired (start.observations (key_fetch op s) can.executable permit) effects
    have arrived := start.after view sys (key_rights op s) (frame_widen frame w.platform.ownsOrdinary)
    obtain ⟨out, later, last⟩ := ih arrived (tick + 1)
    refine ⟨_, ?_, last⟩
    simpa only [Log.child, Log.join, List.length_cons, Nat.add_comm 1,
      List.flatMap_cons] using step.append later


end Discv5.DeriveKeys.RISCV64
