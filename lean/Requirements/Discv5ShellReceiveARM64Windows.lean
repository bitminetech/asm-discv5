import Proofs.Discv5ShellReceiveARM64WindowsPrefix

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary WindowsWait
open Discv5.ShellReceive.ARM64.Linux (PublicView patch)
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def PairPublic {api : APIs} {owner alternate out other : State}
    {socket : Socket} {trace more : List Trace} {effects actual : List (Effect socket)} : Prop :=
  PublicView (event owner).Contains owner alternate ∧ PublicEffects (socket := socket) effects actual ∧
    Finished (api := api) (owner := owner) out trace effects ∧
    Finished (api := api) (owner := alternate) other more actual

def requirements : Requirements where
  image := image
  reference := ∀ api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (api := api) (owner := owner) out trace effects →
    ∃ receipts, Exchange socket deadline effects receipts ∧
      Execution socket deadline .firstClock receipts (.returned (plan.event deadline)) ∧
      out.readReg64 .x0 = 0 ∧ EventImage owner out (plan.event deadline) ∧
      (plan.event deadline = .idle 0 → SamplesDeadline deadline receipts)
  abi := ∀ api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (api := api) (owner := owner) out trace effects →
    Returned owner out ∧ Ambient owner out
  memorySafety := ∀ api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (api := api) (owner := owner) out trace effects →
    TraceWithin api owner trace ∧ Frame owner out ∧ ReceiveInto owner effects ∧
      (stack owner).size = 304 ∧ (event owner).size = 1336
  termination :=
    (∀ api table socket deadline owner (plan : Schedule socket),
      Entry api table socket deadline owner → plan.Valid (api := api) (owner := owner) →
      ∃ out trace effects, Finished (api := api) (owner := owner) out trace effects ∧
        plan.Accepts deadline effects ∧ trace.length ≤ 146 ∧
        (∀ other more actual, plan.Accepts deadline actual →
          Finished (api := api) (owner := owner) other more actual →
          other = out ∧ more = trace ∧ actual = effects) ∧
        (∀ mid observed used pending remaining, Replay api owner socket owner none observed used mid pending →
          plan.inputs deadline = used.map Effect.input ++ remaining →
          observed.length ≤ 146 ∧ used.length ≤ 4 ∧ TraceWithin api owner observed)) ∧
    (∀ api table socket deadline owner (first : Completion), Entry api table socket deadline owner →
      ∃ pending trace, Replay api owner socket owner none trace [.clock first] pending none ∧
        trace.length ≤ 50 ∧ TraceWithin api owner trace ∧
        PendingPoll api owner pending socket (firstInterval deadline first))
  concurrency :=
    (∀ api table socket deadline owner s out old pending trace effects address byte,
      Entry api table socket deadline owner → Peer api owner address →
      (owner.mem.canWrite address 1 = true → Replay api owner socket s old trace effects out pending →
      Entry api table socket deadline (patch owner address byte) ∧
      Replay api (patch owner address byte) socket (patch s address byte) old trace effects
        (patch out address byte) pending)) ∧
    (∀ api table socket deadline owner s out old pending trace effects address byte n,
      Entry api table socket deadline owner → Peer api owner address →
      owner.mem.canWrite address 1 = true →
      Replay api owner socket s old trace effects out pending → n ≤ trace.length →
      ∃ mid other, Prefix api owner socket s old (trace.take n) mid ∧
        Prefix api (patch owner address byte) socket (patch s address byte) old (trace.take n) other ∧
        TraceWithin api owner (trace.take n) ∧
        TraceWithin api (patch owner address byte) (trace.take n) ∧
        Replay api (patch owner address byte) socket (patch s address byte) old trace effects
          (patch out address byte) pending) ∧
    (∀ api table socket deadline owner fd identity, Entry api table socket deadline owner →
      fd ≠ socket.descriptor → Entry api (fun k => if k = fd then identity else table k) socket deadline owner)
  publicTrace := ∀ api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry api table socket deadline owner → Entry api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    trace = more
  disclosure := ∀ api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry api table socket deadline owner → Entry api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    PublicView (event owner).Contains out other
  timing := ∀ (cost : Trace → Nat) api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry api table socket deadline owner → Entry api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    (trace.map cost).sum = (more.map cost).sum
  effects := ∀ api table socket deadline owner out trace effects,
    Entry api table socket deadline owner →
    Finished (api := api) (owner := owner) out trace effects →
    Owns table socket ∧ effects.length ≤ 4 ∧
      ∃ (plan : Schedule socket) (receipts : List Receipt), plan.Accepts deadline effects ∧
        Exchange socket deadline effects receipts ∧
        Execution socket deadline .firstClock receipts (.returned (plan.event deadline))

end Discv5.ShellReceive.ARM64.Windows
