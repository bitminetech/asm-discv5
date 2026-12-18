import Proofs.Discv5ShellOpenARM64WindowsPublic

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Windows (Authority)
open Discv5.ShellReceive.ARM64.Linux (patch)
open Discv5.ShellReceive.ARM64.Windows (Ambient)

/-- A fresh or released context and one exclusive invocation. All OS
requests complete synchronously. The environment supplies fresh socket identities,
valid replies and negotiated version and local address bytes on success. It cannot re-enter on the leased resources. -/
def Admissible (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment) (s : State) : Prop :=
  Entry ep s ∧ Ready .windows ep owner r c.replies ∧ StartupBytes s c ∧ NameBytes s c

def Preserved (s t : State) : Prop :=
  ReturnedABI s t ∧ Ambient s t

def Storage (s t : State) (trace : List Observation) : Prop :=
  TraceWithin s trace ∧ Frame s t ∧
    ∀ j : Nat, 24 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j)

def Transfer (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (out : Output) : Prop :=
  ∃ final, Published .windows ep r final out ∧
    (out.context.Valid ∧ Authority out.context owner final.socket (install .windows owner r final) ∧
      (out.context.reusable ↔ final = .vacant)) ∧
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
    (out.error ≠ 0 → out.endpoint = Discv5.ENREndpoint.Endpoint.empty) ∧
    (out.error = 0 → ∃ h addr, final = .live h ∧ out.context = liveContext .windows h ∧
      Fresh .windows r h ∧ LocalAddress ep addr ∧ Discv5.ShellEndpoint.reference addr = (1, out.endpoint))

def Native (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment)
    (s : State) (effects : List Receipt) : Prop :=
  let plan := reference .windows ep c.replies
  effects = nativeTrace (scratch s) ep c.toExchange ∧
    Corresponds (scratch s) ep c.toExchange effects plan.effects ∧
    Safe .windows ep r .vacant 9 plan ∧ Transfer ep owner r plan.output ∧
    effects.length ≤ 9 ∧ (schedule ep c.replies).Nodup

/-- The public inputs are the endpoint, call layout and OS exchange.
The caller makes invocation timing, resource allocation and use of results
independent of secrets. Costs model scalar instructions on ordinary RAM
under the same public scheduling and cache context. -/
def Paired (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment)
    (s u t z : State) (trace other : List Observation) (effects actual : List Receipt) : Prop :=
  Admissible ep owner r c s ∧ Admissible ep owner r c u ∧ layout s = layout u ∧
    Finished s c t trace effects ∧ Finished u c z other actual

def requirements : Requirements where
  image := image
  reference := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects →
    let out := (reference .windows ep c.replies).output
    t.readReg64 .x0 = out.status ∧ out.status = 0 ∧ inspect s t = resultView ep out
  abi := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Preserved s t
  memorySafety := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Storage s t trace
  termination := ∀ ep owner r c s, Admissible ep owner r c s →
    ∃ t trace effects, Finished s c t trace effects ∧ trace.length ≤ 220 ∧
      (∀ u more actual, Finished s c u more actual → u = t ∧ more = trace ∧ actual = effects) ∧
      ∀ mid pre used pending, Replay s c s pre used mid none pending →
        pre.length ≤ 220 ∧ TraceWithin s pre ∧
        ∃ suffix rest, trace = pre ++ suffix ∧ effects = used ++ rest ∧ Replay s c mid suffix rest t pending none
  concurrency :=
    (∀ ep owner r c s, Admissible ep owner r c s →
      ∀ u trace effects pending, Replay s c s trace effects u none pending →
      ∀ a byte, Peer s a → s.mem.canWrite a 1 = true →
      Replay (patch s a byte) c (patch s a byte) trace effects (patch u a byte) none pending) ∧
    (∀ ep owner r c s (other : ResourceState), Admissible ep owner r c s →
      (∀ h, c.replies.socket = .ok h → other.descriptors h.fd = r.descriptors h.fd) →
      (other.hasReference owner ↔ r.hasReference owner) → Admissible ep owner other c s)
  publicTrace := ∀ ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual → trace = other
  disclosure := ∀ ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual →
    inspect s t = inspect u z ∧ t.readReg64 .x0 = z.readReg64 .x0 ∧ effects = actual
  timing := ∀ (cost : Observation → Nat) ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual →
    (trace.map cost).sum = (other.map cost).sum
  effects := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Native ep owner r c s effects


end Discv5.ShellOpen.ARM64.Windows
