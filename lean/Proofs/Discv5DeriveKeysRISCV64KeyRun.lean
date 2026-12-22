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

open Crypto.Secp256k1.ECDH.RISCV64 (imagesAt codeRegion)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Discv5.IDSign.RISCV64.Linux (ecdh)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (only_fetch native_fetch_grants)

theorem Live.observations (h : Live w m s) {event : List Access}
    (pc : ∀ p n, Access.fetch p n ∈ event → p = s.pc)
    (even : s.pc.toNat % 2 = 0) (exec : s.mem.canExec s.pc 4 = true)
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
    | fetch => exact (native_fetch_grants fetch even exec width seen).observedBytes
    | read | write =>
      simp only [nativeObservation, fetchGranules] at seen
      split at seen <;> (try split at seen) <;> simp at seen

theorem key_run (path : Replay (imagesAt base) s xs t)
    (loaded : Loaded (imagesAt base) s.mem)
    (code : ∀ i, CodeGrants ((imagesAt base).bytes i) ((imagesAt base).address i) s)
    (padding : ∀ i, s.mem.canExec (codeRegion base i).base (codeRegion base i).bytes = true)
    (live : Live w m s) (env : w.Environment) (tick : Nat) :
    ∃ n, Run env tick m (.child xs) n ∧ Live w n t := by
  have cert := ecdh base
  induction path generalizing m tick with
  | nil => exact ⟨_, .nil _ _, live⟩
  | @step s t r op tail fetched permit rest ih =>
    have start := live.peer (env tick)
    obtain ⟨fetch, data⟩ := w.platform.ram _ _ start.system start.rights start.frame start.view
    obtain ⟨even, grant⟩ := cert.window fetched (code r).align (padding r)
    obtain ⟨ast, next, retired, decoded, view, sys, frame, effects⟩ := cert.step loaded start.view
      (w.platform.native _ start.system)
      (w.platform.native _ (start.system.trans (.setNextPC _ _))) fetch (data _) fetched even grant permit
    have before := live.before (live.pc_observed (by decide : 0 < 4) grant)
    have step := Run.step (env := env) (tick := tick) start.view before (.key op decoded)
      retired (start.observations (fun _ _ seen => (only_fetch (op := op) (s := s) seen).1)
        even grant permit) effects
    have arrived := start.after view sys (fun p => (op.permissions s p).symm)
      (frame_widen frame w.platform.ownsOrdinary)
    have exec (p n) := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) p n
    obtain ⟨out, later, last⟩ := ih (loaded.after_step permit)
      (fun i => ⟨(code i).align,(exec _ _).trans (code i).executable⟩)
      (fun i => (exec _ _).trans (padding i)) arrived (tick + 1)
    refine ⟨_, ?_, last⟩
    simpa only [Log.child, Log.join, List.length_cons, Nat.add_comm 1,
      List.flatMap_cons] using step.append later

end Discv5.DeriveKeys.RISCV64
