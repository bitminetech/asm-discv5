import Proofs.Discv5DeriveKeysARM64CopyTrace
import Proofs.Discv5DeriveKeysARM64LocalTrace

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s t u : State} {layout : LinkLayout} {h : Resources layout s}

def Success.events (y : Success h t) :=
  Setup.salt.observations layout (statusRoute t) ++
    copyEvents (frameSP s) (resumePC .salt s) y.saltEvents ++
  Setup.extract.observations layout y.afterSalt ++ y.extractEvents ++
  Setup.label.observations layout y.afterExtract ++
    copyEvents (frameSP s) (resumePC .label s) y.labelEvents ++
  Setup.ids.observations layout y.afterLabel ++
    copyEvents (frameSP s) (resumePC .ids s) y.idEvents ++
  Setup.expand.observations layout y.afterIDs ++ y.expandEvents ++ ending y.final

theorem Success.native (y : Success h t) (w : Wrapper layout s)
    {xs} (call : AtReturn layout s t xs) :
    FetchedTrace (program s.pc layout) (statusRoute t) y.events
      (runDecoded leave (successTail y.final)) := by
  obtain ⟨active, pc, _⟩ := h.toAdmitted.accept call y.scalarOK
  have a := w.setup .salt active pc y.saltMove.moved.stage
  have b := w.setup .extract y.extractReady.source y.saltMove.moved.done.pc y.extractReady.stage
  have c := w.setup .label y.derived.active y.derived.pc y.labelMove.moved.stage
  have d := w.setup .ids y.labelMove.moved.done.active y.labelMove.moved.done.pc y.idMove.moved.stage
  have e := w.setup .expand y.expandReady.source y.idMove.moved.done.pc y.expandReady.stage
  have i := y.expandReady.dispatch h.geometry layout
  have endPC : y.final.pc = s.pc + 312#64 := y.expandRun.result.pc.trans i.link
  have finish := (w.success h.toAdmitted y.active endPC y.published y.leaving).1
  have salt := a.append y.saltMove.trace
  have keyed := (salt.append b).append (hash_trace y.extractRun.run)
  have label := (keyed.append c).append y.labelMove.trace
  have ids := (label.append d).append y.idMove.trace
  exact (((ids.append e).append (hash_trace y.expandRun.run)).append finish)

def Route.events {out : State} : Route h t out → List InstructionObservation
  | .reject .. => decodedEvents leave (statusRoute t)
  | .publish path _ => path.events

def Sequence.events (m : Sequence h u) :=
  startEvents layout s ++ m.ecdhEvents ++ branchEvents m.returned ++ m.route.events

theorem Sequence.native (m : Sequence h u) (w : Wrapper layout s) :
    FetchedTrace (program s.pc layout) s m.events u := by
  apply (w.front h.toAdmitted m.ecdh).append
  cases m.route with
  | reject _ ready _ eq =>
    exact Eq.mpr (congrArg (FetchedTrace _ _ _) eq) (w.finish h.toAdmitted ready (h.opened.progress (t := m.returned) m.ecdh)).1
  | publish y eq =>
    exact Eq.mpr (congrArg (FetchedTrace _ _ _) eq) (y.native w m.ecdh)

end Discv5.DeriveKeys.ARM64
