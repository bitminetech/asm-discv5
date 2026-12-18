import Proofs.Discv5ShellOpenARM64MacOSPublic

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)
open Discv5.ShellReceive.ARM64.Linux (patch)
open Discv5.ShellReceive.ARM64.Windows (Ambient)

section
variable [host : Host]

/-- A fresh or released context and one exclusive invocation. All OS
requests complete synchronously. The environment supplies fresh descriptor
identities, replies for issued requests, stable thread-local errno and valid
bytes on successful getsockname. Calls cannot cancel or re-enter the thread.
The public host supplies the loaded export addresses and initial binding state. -/
def Admissible (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment) (s : State) : Prop :=
  Entry ep s ∧ Available ep owner r c ∧ NameBytes s c

def Preserved (s t : State) : Prop :=
  ReturnedABI s t ∧ Ambient s t

def Storage (s t : State) (trace : List Observation) : Prop :=
  TraceWithin s trace ∧ Frame s t ∧
    ∀ j : Nat, 16 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j)

def Transfer (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (out : Output) : Prop :=
  ∃ final, Published .macos ep r final out ∧
    out.context.slot = Discv5.ShellClose.Linux.slot final.socket ∧
    Owns (install .macos owner r final).descriptors final.socket ∧ final.reference .macos = false ∧
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
    (out.error ≠ 0 → out.endpoint = Discv5.ENREndpoint.Endpoint.empty) ∧
    (out.error = 0 → ∃ h addr, final = .live h ∧ out.context = liveContext .macos h ∧
      Fresh .macos r h ∧ LocalAddress ep addr ∧ Discv5.ShellEndpoint.reference addr = (1, out.endpoint))

def Native (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment)
    (s : State) (effects : List Receipt) : Prop :=
  let plan := reference .macos ep c.replies
  effects = nativeTrace (scratch s) ep c.toExchange ∧
    Corresponds (scratch s) ep c.toExchange effects plan.effects ∧
    Safe .macos ep r .vacant 9 plan ∧ Transfer ep owner r plan.output ∧
    effects.length ≤ 6 ∧ (schedule ep c.replies).Nodup

/-- The public inputs are the endpoint, call layout and OS exchange.
The caller makes invocation timing, resource allocation and use of results
independent of secrets. Costs model scalar instructions on ordinary RAM
under the same public scheduling and cache context. -/
def Paired (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Environment)
    (s u t z : State) (trace other : List Observation) (effects actual : List Receipt) : Prop :=
  Admissible ep owner r c s ∧ Admissible ep owner r c u ∧ layout s = layout u ∧
    Finished s c t trace effects ∧ Finished u c z other actual

end

def requirements : Requirements where
  image := image
  reference := ∀ [Host] ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects →
    let out := (reference .macos ep c.replies).output
    t.readReg64 .x0 = out.status ∧ out.status = 0 ∧ inspect s t = resultView ep out
  abi := ∀ [Host] ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Preserved s t
  memorySafety := ∀ [Host] ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Storage s t trace
  termination := ∀ [Host] ep owner r c s, Admissible ep owner r c s →
    ∃ t trace effects, Finished s c t trace effects ∧ trace.length ≤ 256 ∧
      (∀ u more actual, Finished s c u more actual → u = t ∧ more = trace ∧ actual = effects) ∧
      ∀ mid pre used, Replay s c s pre used mid →
        pre.length ≤ 256 ∧ TraceWithin s pre ∧
        ∃ suffix rest, trace = pre ++ suffix ∧ effects = used ++ rest ∧ Replay s c mid suffix rest t
  concurrency :=
    (∀ [Host] ep owner r c s, Admissible ep owner r c s →
      ∀ u trace effects, Replay s c s trace effects u →
      ∀ a byte, Peer s a → s.mem.canWrite a 1 = true →
      Replay (patch s a byte) c (patch s a byte) trace effects (patch u a byte)) ∧
    (∀ [Host] ep owner r c s (other : ResourceState), Admissible ep owner r c s →
      (∀ h, c.replies.socket = .ok h → other.descriptors h.fd = r.descriptors h.fd) →
      (other.hasReference owner ↔ r.hasReference owner) → Admissible ep owner other c s)
  publicTrace := ∀ [Host] ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual → trace = other
  disclosure := ∀ [Host] ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual →
    inspect s t = inspect u z ∧ t.readReg64 .x0 = z.readReg64 .x0 ∧ effects = actual
  timing := ∀ [Host] (cost : Observation → Nat) ep owner r c s u t z trace other effects actual,
    Paired ep owner r c s u t z trace other effects actual →
    (trace.map cost).sum = (other.map cost).sum
  effects := ∀ [Host] ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Native ep owner r c s effects


end Discv5.ShellOpen.ARM64.MacOS
