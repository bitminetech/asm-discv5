import Proofs.Discv5DeriveKeysRISCV64Report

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

open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

open Crypto.HMACSHA256.RISCV64 (entryStepBound)
open Crypto.HKDFSHA256.RISCV64 (expandStepBound)
open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructionLimit)

attribute [local irreducible] entryStepBound expandStepBound instructionLimit

def limit := instructionLimit + entryStepBound 63 33 136 + expandStepBound 32 90 + 1217

private theorem local_steps (layout : LinkLayout) :
    (entryPrefix layout).length + (testSites layout).length +
    (invalidSites layout).length + (exitSuffix layout).length +
    (Setup.salt.block layout).length + (Setup.extract.block layout).length +
    (Setup.label.block layout).length + (Setup.ids.block layout).length +
    (Setup.expand.block layout).length + (publishSites layout).length + (jumpSites layout).length ≤ 128 := by
  cases layout <;> decide +kernel

theorem Transfer.length (move : Transfer layout piece s t u ev) :
    ev.length = 7 * piece.size + 2 := by
  obtain ⟨_, _, _, _, _, _, run⟩ := move.native
  exact run.length

theorem Sequence.bound (seq : Sequence l u) : seq.report.steps ≤ limit := by
  have first := seq.ecdh.bound
  have localCount := local_steps layout
  unfold Sequence.report limit
  cases seq.route with
  | reject =>
    simp only [Route.report, Log.reject, Log.start, Log.block, Log.child, Log.join, Log.branch]
    omega
  | publish y =>
    have extract := y.extractRun.bound
    change y.extractEvents.length ≤ entryStepBound (inputs s).challenge.toArray.size
      (shared s seq.returned).size 136 + 6 at extract
    rw [(inputs s).challenge.size_toArray, y.extractReady.length] at extract
    have expand := y.count
    simp only [Route.report, Success.finish, Success.body, Log.move, Log.hash, Log.setup, Log.copy,
      Log.start, Log.block, Log.child, Log.join, Log.branch, copySetup, y.saltMove.length,
      y.labelMove.length, y.idMove.length, Piece.size]
    omega


end Discv5.DeriveKeys.RISCV64
