import Proofs.Discv5DeriveKeysRISCV64LogPublic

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

open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

theorem Sequence.report_public (one : Sequence l u) (two : Sequence k v)
    (p : Public s t) {machine : RegisterMachine}
    (profile : Discv5.Reseed.RISCV64.UserDecodeProfile machine) : one.report = two.report := by
  obtain ⟨events, status⟩ := one.publicECDH two p profile
  have left := l.toAdmitted.resume one.ecdh
  have right := k.toAdmitted.resume two.ecdh
  have pc : one.returned.pc = two.returned.pc := by rw [left.pc, right.pc, p.pc]
  have test := (test_block layout).log_eq pc rfl
  rw [Sequence.report, Sequence.report, events, p.start, test]
  cases one.route with
  | reject bad ready _ _ =>
    cases two.route with
    | reject second final _ _ =>
      have branch : (checkStatus.step one.returned).pc = (checkStatus.step two.returned).pc := by
        rw [branch_effect, branch_effect, if_neg (show one.returned.reg 10 ≠ 0#64 from mt left.accepted.mp bad),
          if_neg (show two.returned.reg 10 ≠ 0#64 from mt right.accepted.mp second)]
        exact congrArg (· + 224#64) pc
      have same := (invalid_block layout).log_eq branch rfl
      simp only [Route.report, Log.reject, same, p.leave layout ready final]
    | publish y _ => exact (bad (status.trans y.scalarOK)).elim
  | publish x _ =>
    cases two.route with
    | reject bad _ _ _ => exact (bad (status.symm.trans x.scalarOK)).elim
    | publish y _ => exact x.finish_public y p one.ecdh two.ecdh _


end Discv5.DeriveKeys.RISCV64
