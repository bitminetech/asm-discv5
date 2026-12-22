import ImportedProofs.Secp256k1Sign.WhoExpandARM64

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {s t u v : State} {layout : LinkLayout} {events : List InstructionObservation}

/-- An embedded wrapper returns to executable instructions in the caller. -/
structure ResidentBody (layout : LinkLayout) (s : State) : Prop where
  loaded : (image layout s.pc).CodeLoaded s.mem
  separate : safeText s (image layout s.pc)
  apart : (buffers s).output.Disjoint ⟨(image layout s.pc).base, (image layout s.pc).code.length⟩
  external : s.mem.canExec (s.readReg64 .lr) 4 = false

theorem ResidentBody.last {code} (w : ResidentBody layout s)
    (out : Outcome (buffers s) (stack s) s.mem t.mem code) :
    (image layout s.pc).CodeLoaded t.mem := by
  obtain ⟨aligned, fit, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp w.loaded
  refine Crypto.ARM64.Imported.codeLoaded_iff.mpr ⟨aligned, fit, ?_⟩
  intro j hj
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset
    ⟨(image layout s.pc).base, (image layout s.pc).code.length⟩ fit j hj
  have eq := out.outside _ (fun h => w.separate _ ⟨h, hit⟩) (fun _ h => w.apart _ ⟨h, hit⟩)
  obtain ⟨byte, perm, notLazy⟩ := bytes j hj
  refine ⟨(Crypto.ARM64.Imported.read8_of_cell _ eq).trans byte, ?_, ?_⟩
  · unfold Arm64.Memory.perm; rw [eq]; exact perm
  · unfold Arm64.Memory.isLazyFree; rw [eq]; exact notLazy

theorem ResidentBody.finish (w : ResidentBody layout s) (initial : Admitted layout s)
    (ready : ReadyToLeave s t) (forward : Forward s.mem t.mem) :
    FetchedTrace (program s.pc layout) t (decodedEvents leave t) (runDecoded leave t) := by
  obtain ⟨_, pc, _, _, mem, live⟩ :=
    restore_abi ready.stack ready.spills (initial.grants.exit initial.geometry ready.stack forward)
  have last := (body_decoded layout).2.2.2.2.2.2.2.2.2
  exact fragment_trace last ready.pc (w.last ready.outcome) (live.trans ready.live)

theorem ResidentBody.success (w : ResidentBody layout s) (initial : Admitted layout s)
    (active : Active s v) (pc : v.pc = s.pc + 312#64)
    (done : Published v (written v)) (ready : ReadyToLeave s (successTail v)) :
    FetchedTrace (program s.pc layout) v (ending v) (runDecoded leave (successTail v)) := by
  have check := (body_decoded layout).2.2.2.2.2.2.2.2.1
  have loaded := transferText w.separate w.loaded active.outside
  have start := fragment_trace check pc loaded (done.live.trans active.live)
  have finish := w.finish initial ready (active.progress.trans done.forward)
  exact start.append finish

theorem ResidentBody.beginCall (w : ResidentBody layout s) (h : Admitted layout s) :
    FetchedTrace (program s.pc layout) s (startEvents layout s) (ecdhEntry layout s (opening s)) := by
  have pc : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  have live : (opening s).status = .Running := h.opened.live.trans h.live
  have start := fragment_trace (body_decoded layout).1 pc w.loaded live
  have code := transferText (v := opening s) w.separate w.loaded (h.opened.outside h.geometry)
  exact start.append (call_trace .ecdh h.opened.pc code live)

theorem ResidentBody.branch (w : ResidentBody layout s) (e : Resumed s t) :
    FetchedTrace (program s.pc layout) t (branchEvents t) (statusRoute t) := by
  exact route_trace e.pc (transferText w.separate w.loaded e.outside) e.live

theorem ResidentBody.front (w : ResidentBody layout s) (h : Admitted layout s)
    (call : AtReturn layout s t events) :
    FetchedTrace (program s.pc layout) s (startEvents layout s ++ events ++ branchEvents t)
      (statusRoute t) :=
  ((w.beginCall h).append (linked_trace call.run)).append (w.branch (h.resume call))

theorem ResidentBody.setup (w : ResidentBody layout s) (b : Setup)
    (source : Active s t) (pc : t.pc = s.pc + BitVec.ofNat 64 b.offset)
    (step : Staged b s t (b.prepare t)) :
    FetchedTrace (program s.pc layout) t (b.observations layout t) (b.child layout s (b.prepare t)) := by
  have start := fragment_trace (b.checked layout) pc
    (transferText w.separate w.loaded source.outside) step.active.live
  have jump := call_trace b.edge step.pc (transferText w.separate w.loaded step.active.outside)
    step.active.live
  exact start.append jump

variable {h : Resources layout s}

theorem Success.embedded (y : Success h t) (w : ResidentBody layout s)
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
  have finish := w.success h.toAdmitted y.active endPC y.published y.leaving
  have salt := a.append y.saltMove.trace
  have keyed := (salt.append b).append (hash_trace y.extractRun.run)
  have label := (keyed.append c).append y.labelMove.trace
  have ids := (label.append d).append y.idMove.trace
  exact (((ids.append e).append (hash_trace y.expandRun.run)).append finish)

theorem Sequence.embedded (m : Sequence h u) (w : ResidentBody layout s) :
    FetchedTrace (program s.pc layout) s m.events u := by
  apply (w.front h.toAdmitted m.ecdh).append
  cases m.route with
  | reject _ ready _ eq =>
    exact Eq.mpr (congrArg (FetchedTrace _ _ _) eq) (w.finish h.toAdmitted ready (h.opened.progress (t := m.returned) m.ecdh))
  | publish y eq =>
    exact Eq.mpr (congrArg (FetchedTrace _ _ _) eq) (y.embedded w m.ecdh)

end Discv5.DeriveKeys.ARM64
