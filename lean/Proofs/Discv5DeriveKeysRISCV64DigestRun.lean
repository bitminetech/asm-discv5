import Proofs.Discv5DeriveKeysRISCV64DigestWindow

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

open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (ProgramExecution ProgramStep ShaCode shaAddress localBodies
  routineAddress allPerm_eq_of_perm)
open Discv5.Imported.HKDFExtract.RISCV64.User (LocalFetch SHAText)
open Discv5.Imported.HKDFExpand.RISCV64.User (LocalTextAuthority)
open Discv5.Reseed.RISCV64 (subExec)

open private user_step from ImportedProofs.Discv5HKDFExpand.UserDecode.Replay

theorem digest_run (path : ProgramExecution base s xs t)
    (code : ShaCode (shaAddress base) s.mem) (padded : DigestWindow base w.initial)
    (live : Live w m s) (env : w.Environment) (tick : Nat) :
    ∃ n, Run env tick m (.child xs) n ∧ Live w n t := by
  induction path generalizing m tick with
  | nil => exact ⟨_, .nil _ _, live⟩
  | @cons s next t event tail step rest ih =>
    have start := live.peer (env tick)
    obtain ⟨fetch, data⟩ := w.platform.ram _ _ start.system start.rights start.frame start.view
    have windows := padded.keep start.rights
    obtain ⟨even, exec, pc, permit⟩ := windows.grants code step
    obtain ⟨ast, after, ran, view, stable, frame, effects⟩ :=
      user_step step start.view (w.platform.native _ start.system)
        (fun _ => w.platform.native _ (start.system.trans (.setNextPC _ _)))
        fetch (windows.authority start even) data (windows.text code) code.valid code.aligned
    have before := live.before (live.pc_observed (by decide : 0 < 4) exec)
    have one := Run.step (env := env) (tick := tick) start.view before (.digest step)
      ran (start.observations pc even exec permit) effects
    have arrived := start.after view stable (fun p => (step.perm p).symm)
      (frame_widen frame w.platform.ownsOrdinary)
    obtain ⟨out, later, last⟩ := ih (code.preserved_by_execution (.cons step (.nil _)))
      arrived (tick + 1)
    refine ⟨_, ?_, last⟩
    simpa only [Log.child, Log.join, List.length_cons, Nat.add_comm 1,
      List.flatMap_cons] using one.append later


end Discv5.DeriveKeys.RISCV64
