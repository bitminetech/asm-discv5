import Proofs.Discv5ShellReceiveX86_64WindowsPrefix

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary WindowsWait
open Discv5.ShellReceive.X86_64.Linux (erase)
open Discv5.ShellNow.X86_64.Windows (Grants Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def PairPublic {g : Grants} {api : APIs} {owner alternate out other : Cpu}
    {socket : Socket} {trace more : List Trace} {effects actual : List (Effect socket)} : Prop :=
  erase (hidden owner) owner = erase (hidden owner) alternate ∧ PublicEffects (socket := socket) effects actual ∧
    Finished (g := g) (api := api) (owner := owner) out trace effects ∧
    Finished (g := g) (api := api) (owner := alternate) other more actual

def requirements : Requirements where
  image := image
  reference := ∀ g api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry g api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (g := g) (api := api) (owner := owner) out trace effects →
    ∃ receipts, Exchange socket deadline effects receipts ∧
      Execution socket deadline .firstClock receipts (.returned (plan.event deadline)) ∧
      out.regs.rax = 0 ∧ EventImage owner out (plan.event deadline) ∧
      (plan.event deadline = .idle 0 → SamplesDeadline deadline receipts)
  abi := ∀ g api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry g api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (g := g) (api := api) (owner := owner) out trace effects →
    Returned owner out ∧ Ambient owner out
  memorySafety := ∀ g api table socket deadline owner out trace effects (plan : Schedule socket),
    Entry g api table socket deadline owner →
    plan.Accepts deadline effects →
    Finished (g := g) (api := api) (owner := owner) out trace effects →
    TraceWithin g api owner trace ∧ Frame owner out ∧ ReceiveInto owner effects ∧
      (stack owner).size = 304 ∧ (event owner).size = 1336
  termination :=
    (∀ g api table socket deadline owner (plan : Schedule socket),
      Entry g api table socket deadline owner → plan.Valid (g := g) (api := api) (owner := owner) →
      ∃ out trace effects, Finished (g := g) (api := api) (owner := owner) out trace effects ∧
        plan.Accepts deadline effects ∧ trace.length ≤ 120 ∧
        (∀ other more actual, plan.Accepts deadline actual →
          Finished (g := g) (api := api) (owner := owner) other more actual →
          other = out ∧ more = trace ∧ actual = effects) ∧
        (∀ mid observed used pending remaining, Replay g api owner socket owner none observed used mid pending →
          plan.inputs deadline = used.map Effect.input ++ remaining →
          observed.length ≤ 120 ∧ used.length ≤ 4 ∧ TraceWithin g api owner observed)) ∧
    (∀ g api table socket deadline owner (first : Completion), Entry g api table socket deadline owner →
      ∃ pending trace, Replay g api owner socket owner none trace [.clock first] pending none ∧
        trace.length ≤ 42 ∧ TraceWithin g api owner trace ∧
        PendingPoll g api owner pending socket (firstInterval deadline first))
  concurrency :=
    (∀ g api table socket deadline owner s out old pending trace effects address byte,
      Entry g api table socket deadline owner → Peer api owner address →
      (g.writable address → canonical address = true → Replay g api owner socket s old trace effects out pending →
      Entry g api table socket deadline (patch owner address byte) ∧
      Replay g api (patch owner address byte) socket (patch s address byte) old trace effects
        (patch out address byte) pending)) ∧
    (∀ g api table socket deadline owner s out old pending trace effects address byte n,
      Entry g api table socket deadline owner → Peer api owner address →
      g.writable address → canonical address = true →
      Replay g api owner socket s old trace effects out pending → n ≤ trace.length →
      ∃ mid other, Prefix g api owner socket s old (trace.take n) mid ∧
        Prefix g api (patch owner address byte) socket (patch s address byte) old (trace.take n) other ∧
        TraceWithin g api owner (trace.take n) ∧
        TraceWithin g api (patch owner address byte) (trace.take n) ∧
        Replay g api (patch owner address byte) socket (patch s address byte) old trace effects
          (patch out address byte) pending) ∧
    (∀ g api table socket deadline owner fd identity, Entry g api table socket deadline owner →
      fd ≠ socket.descriptor → Entry g api (fun k => if k = fd then identity else table k) socket deadline owner)
  publicTrace := ∀ g api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry g api table socket deadline owner → Entry g api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (g := g) (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    trace = more
  disclosure := ∀ g api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry g api table socket deadline owner → Entry g api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (g := g) (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    erase (hidden owner) out = erase (hidden owner) other
  timing := ∀ (cost : Trace → Nat) g api table socket deadline owner alternate out other trace more effects actual (plan : Schedule socket),
    Entry g api table socket deadline owner → Entry g api table socket deadline alternate →
    plan.Accepts deadline effects →
    PairPublic (g := g) (api := api) (owner := owner) (alternate := alternate) (socket := socket)
      (out := out) (other := other) (trace := trace) (more := more) (effects := effects) (actual := actual) →
    (trace.map cost).sum = (more.map cost).sum
  effects := ∀ g api table socket deadline owner out trace effects,
    Entry g api table socket deadline owner →
    Finished (g := g) (api := api) (owner := owner) out trace effects →
    Owns table socket ∧ effects.length ≤ 4 ∧
      ∃ (plan : Schedule socket) (receipts : List Receipt), plan.Accepts deadline effects ∧
        Exchange socket deadline effects receipts ∧
        Execution socket deadline .firstClock receipts (.returned (plan.event deadline))

end Discv5.ShellReceive.X86_64.Windows
