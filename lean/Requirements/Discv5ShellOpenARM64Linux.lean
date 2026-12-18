import Proofs.Discv5ShellOpenARM64LinuxPublic

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)
open Discv5.ShellReceive.ARM64.Linux (ambient patch)

/-- A fresh or released context and one exclusive invocation. All OS
requests complete synchronously. The environment supplies fresh descriptor
identities, replies for issued requests, and valid bytes on successful
getsockname. It cannot re-enter on the leased resources. -/
def Admissible (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange) (s : State) : Prop :=
  Entry ep s ∧ Available ep owner r c ∧ NameBytes s c

def Preserved (s t : State) : Prop :=
  ReturnedABI s t ∧ ambient t = ambient s ∧
    ∀ reg : BitVec 5, reg = 18 ∨ reg = 25 ∨ reg = 26 ∨ reg = 27 ∨ reg = 28 →
      t.readReg64 (.gpr reg) = s.readReg64 (.gpr reg)

def Storage (s t : State) (trace : List Observation) : Prop :=
  TraceWithin s trace ∧ Frame s t ∧
    ∀ j : Nat, 16 ≤ j → j < 64 → t.mem.cells ((context s).base + BitVec.ofNat 64 j) =
      s.mem.cells ((context s).base + BitVec.ofNat 64 j)

def Transfer (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (out : Output) : Prop :=
  ∃ final, Published .linux ep r final out ∧
    out.context.slot = Discv5.ShellClose.Linux.slot final.socket ∧
    Owns (install .linux owner r final).descriptors final.socket ∧ final.reference .linux = false ∧
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
    (out.error ≠ 0 → out.endpoint = Discv5.ENREndpoint.Endpoint.empty) ∧
    (out.error = 0 → ∃ h addr, final = .live h ∧ out.context = liveContext .linux h ∧
      Fresh .linux r h ∧ LocalAddress ep addr ∧ Discv5.ShellEndpoint.reference addr = (1, out.endpoint))

def Native (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange)
    (s : State) (effects : List Receipt) : Prop :=
  let plan := reference .linux ep c.replies
  effects = nativeTrace generic (scratch s) ep c ∧
    Corresponds generic (scratch s) ep c effects plan.effects ∧
    Safe .linux ep r .vacant 9 plan ∧ Transfer ep owner r plan.output ∧
    effects.length ≤ 5 ∧ (schedule ep c.replies).Nodup

/-- The public inputs are the endpoint, call layout and OS exchange.
The caller makes invocation timing, resource allocation and use of results
independent of secrets. Costs model scalar instructions on ordinary RAM
under the same public scheduling and cache context. -/
def Paired (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange)
    (s u t z : State) (trace other : List Observation) (effects actual : List Receipt) : Prop :=
  Admissible ep owner r c s ∧ Admissible ep owner r c u ∧ layout s = layout u ∧
    Finished s c t trace effects ∧ Finished u c z other actual

def requirements : Requirements where
  image := image
  reference := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects →
    let out := (reference .linux ep c.replies).output
    t.readReg64 .x0 = out.status ∧ out.status = 0 ∧ inspect s t = resultView ep out
  abi := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Preserved s t
  memorySafety := ∀ ep owner r c s t trace effects,
    Admissible ep owner r c s → Finished s c t trace effects → Storage s t trace
  termination := ∀ ep owner r c s, Admissible ep owner r c s →
    ∃ t trace effects, Finished s c t trace effects ∧ trace.length ≤ 160 ∧
      (∀ u more actual, Finished s c u more actual → u = t ∧ more = trace ∧ actual = effects) ∧
      ∀ mid pre used, Replay s c s pre used mid →
        pre.length ≤ 160 ∧ TraceWithin s pre ∧
        ∃ suffix rest, trace = pre ++ suffix ∧ effects = used ++ rest ∧ Replay s c mid suffix rest t
  concurrency :=
    (∀ ep owner r c s, Admissible ep owner r c s →
      ∀ u trace effects, Replay s c s trace effects u →
      ∀ a byte, Peer s a → s.mem.canWrite a 1 = true →
      Replay (patch s a byte) c (patch s a byte) trace effects (patch u a byte)) ∧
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


end Discv5.ShellOpen.ARM64.Linux
