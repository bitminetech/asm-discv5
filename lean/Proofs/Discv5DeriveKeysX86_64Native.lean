import Proofs.Discv5DeriveKeysX86_64DigestSchedule

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.X86_64 (Environment platformState ReportedAccess)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution)
open Crypto.X86_64.FieldReplay (fetch)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

variable {h : Resources layout s a} {w : Wrapper layout s a} {es : List Event}

def Success.events (p : Success h t) : List InstructionObservation :=
  linkedTrace (parentTrace statusBranch t) ++
    (linkedTrace (dispatchTrace layout .salt (statusRoute t)) ++ copyTrace p.saltEvents) ++
    (linkedTrace (dispatchTrace layout .extract p.afterSalt) ++ linkedTrace p.extractEvents) ++
    (linkedTrace (dispatchTrace layout .label p.afterExtract) ++ copyTrace p.labelEvents) ++
    (linkedTrace (dispatchTrace layout .ids p.afterLabel) ++ copyTrace p.idEvents) ++
    (linkedTrace (dispatchTrace layout .expand p.afterIDs) ++ linkedTrace p.expandEvents) ++
    linkedTrace (finishTrace p.final)

def Route.events : Route h t u → List InstructionObservation
  | .reject .. => linkedTrace (failureTrace t)
  | .publish p _ => p.events

def Sequence.events (run : Sequence h u) : List InstructionObservation :=
  linkedTrace (front layout s) ++ linkedTrace run.ecdhEvents ++ run.route.events

theorem Success.finalPC (p : Success h t) : p.final.rip = s.rip + 383#64 :=
  (p.expandReady.dispatch h.geometry layout).resume h.geometry p.expandRun.result |>.2

theorem Success.safe (p : Success w.toResources t) (rights : ScopedAuthority b a)
    (call : AtReturn layout s t a es) :
    Safe layout s a b t p.events (execute leave (successTail p.final)) := by
  have returned := w.toAdmitted.resume call
  obtain ⟨active, atSalt, _⟩ := w.toAdmitted.accept call p.scalarOK w.direction
  have test := w.localSafe rights (w.accept returned.toAfterECDH p.scalarOK) (w.resident returned.outside)
  have salt := p.saltMove.safe w rights active atSalt
  have extract := (w.staged rights p.extractReady.source .extract p.saltMove.moved.done.pc).append
    (hash_safe (extract_subgrant _ _ a) rights p.extractRun.run)
  have label := p.labelMove.safe w rights p.derived.active p.derived.pc
  have ids := p.idMove.safe w rights p.labelMove.moved.done.active p.labelMove.moved.done.pc
  have expand := (w.staged rights p.expandReady.source .expand p.idMove.moved.done.pc).append
    (hash_safe (expand_subgrant _ _ a) rights p.expandRun.run)
  have finish := w.localSafe rights (w.finish p.active p.finalPC p.published p.leaving p.completed)
    (w.resident p.active.outside)
  exact (((((test.append salt).append extract).append label).append ids).append expand).append finish

theorem Sequence.safe (run : Sequence w.toResources u) (rights : ScopedAuthority b a) :
    Safe layout s a b s run.events u := by
  apply (w.start rights run.ecdh).append
  obtain ⟨t, es, call, route⟩ := run
  change Safe layout s a b t route.events u
  cases route with
  | reject bad ready done eq =>
    have returned := w.toAdmitted.resume call
    subst u
    exact w.localSafe rights (w.failure returned.toAfterECDH bad ready done) (w.resident returned.outside)
  | publish p eq =>
    subst u
    exact p.safe (w := w) rights call

end Discv5.DeriveKeys.X86_64
