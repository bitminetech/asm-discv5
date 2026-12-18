import Proofs.Discv5DeriveKeysRISCV64Stages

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

variable {h : Resources layout s}

def Success.body (path : Success h t) (log : Log) : Log :=
  let salt := log.move layout .salt s (statusRoute t) path.saltEvents
  let extract := salt.hash layout .extract s path.afterSalt path.extractEvents
  let label := extract.move layout .label s path.afterExtract path.labelEvents
  let ids := label.move layout .ids s path.afterLabel path.idEvents
  ids.hash layout .expand s path.afterIDs path.expandEvents

def Success.finish (path : Success h t) (log : Log) : Log :=
  let publish := (path.body log).join (.block path.final (publishSites layout))
  let skip := publish.join (.block (written path.final) (jumpSites layout))
  skip.join (.block (successTail path.final) (exitSuffix layout))

def Log.reject (layout : LinkLayout) (t : CPU) (log : Log) : Log :=
  (log.join (.block (checkStatus.step t) (invalidSites layout))).join
    (.block (statusRoute t) (exitSuffix layout))

def Route.report (route : Route h t u) (log : Log) : Log :=
  match route with
  | .reject .. => log.reject layout t
  | .publish path _ => path.finish log

def Sequence.report (seq : Sequence h u) : Log :=
  seq.route.report ((Log.start layout s seq.ecdhEvents).join (.block seq.returned (testSites layout)))

theorem Invocation.success (c : Invocation layout) {env : c.Environment}
    (call : AtReturn layout c.cpu t xs) (ok : ecdhStatus (inputs c.cpu) = 0)
    (beginning : Reached env tick log (statusRoute t)) :
    ∃ p : Success c.wrapper.toResources t, Reached env tick (p.body log) p.final := by
  have h := c.wrapper
  obtain ⟨active, pc, _⟩ := h.toAdmitted.accept call ok
  obtain ⟨salted, saltEvents, saltMove, saltEnd⟩ :=
    c.transfer beginning active .salt pc (fun eq => by contradiction)
  have extractReady := h.toAdmitted.extract call ok saltMove.moved
  obtain ⟨keyed, extractEvents, extractRun, derived, extractEnd⟩ :=
    c.extract saltEnd extractReady saltMove.moved.done.pc
  obtain ⟨labeled, labelEvents, labelMove, labelEnd⟩ :=
    c.transfer extractEnd derived.active .label derived.pc (fun eq => by contradiction)
  obtain ⟨combined, idEvents, idMove, idsEnd⟩ :=
    c.transfer labelEnd labelMove.moved.done.active .ids labelMove.moved.done.pc labelMove.moved.done.next
  have expandReady := derived.expand h.toAdmitted labelMove.moved idMove.moved
  have expandSite := expandReady.dispatch h.geometry layout
  obtain ⟨out, expandEvents, expandRun, result⟩ := c.expand idsEnd expandReady idMove.moved.done.pc
  obtain ⟨bound, returned, published, leaving, complete⟩ :=
    expandSite.complete h.geometry h.grants h.hash h.expandLink
      h.toAdmitted expandReady.answer expandRun
  exact ⟨⟨ok, salted, saltEvents, saltMove, extractReady, keyed, extractEvents, extractRun,
    derived, labeled, labelEvents, labelMove, combined, idEvents, idMove, expandReady,
    out, expandEvents, expandRun, bound, returned, published, leaving, complete⟩, result⟩

theorem Invocation.realize (c : Invocation layout) (env : c.Environment) (tick : Nat) :
    ∃ u, ∃ seq : Sequence c.wrapper.toResources u, Reached env tick seq.report u := by
  obtain ⟨t, es, call⟩ := c.wrapper.toAdmitted.invoke
  have head := c.opened call env tick
  by_cases ok : ecdhStatus (inputs c.cpu) = 0
  · have accepted := head.block (c.wrapper.acceptPath call ok)
    obtain ⟨p, expanded⟩ := c.success call ok accepted
    have published := expanded.block (c.wrapper.publishPath p)
    have jumped := published.block (c.wrapper.jumpPath p)
    exact ⟨_, ⟨t, es, call, .publish p rfl⟩, jumped.block (c.wrapper.finishPath p)⟩
  · obtain ⟨ready, done⟩ := c.wrapper.toAdmitted.reject call ok
    have tested := head.block (c.wrapper.testPath call)
    have invalid := tested.block (c.wrapper.rejectPath call ok)
    exact ⟨_, ⟨t, es, call, .reject ok ready done rfl⟩, invalid.block (c.wrapper.rejectExit call ok)⟩


end Discv5.DeriveKeys.RISCV64
