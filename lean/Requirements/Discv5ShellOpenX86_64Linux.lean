import Proofs.Discv5ShellOpenX86_64LinuxRace

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux


open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)
open Discv5.ShellReceive.X86_64.Linux (patch)

/-- A fresh or released context and one exclusive invocation. All OS
requests complete synchronously. The environment supplies fresh descriptor
identities, replies for issued requests, and valid bytes on successful
getsockname. It cannot re-enter on the leased resources. -/
def Admissible (g : Grants) (ep : UDPEndpoint) (owner : Nat) (r : ResourceState)
    (c : Exchange) (s : Cpu) : Prop :=
  Entry g ep s ∧ Available ep owner r c ∧ NameBytes s c

def Preserved (s t : Cpu) : Prop := ResultABI s t ∧ Ambient s t

def Storage (s t : Cpu) (trace : List Observation) : Prop :=
  TraceWithin s trace ∧ Tail s t ∧ Frame s t

def Transfer (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (out : Output) : Prop :=
  ∃ final, Published .linux ep r final out ∧
    out.context.slot = Discv5.ShellClose.Linux.slot final.socket ∧
    Owns (install .linux owner r final).descriptors final.socket ∧ final.reference .linux = false ∧
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
    (out.error ≠ 0 → out.endpoint = Discv5.ENREndpoint.Endpoint.empty) ∧
    (out.error = 0 → ∃ h addr, final = .live h ∧ out.context = liveContext .linux h ∧
      Fresh .linux r h ∧ LocalAddress ep addr ∧ Discv5.ShellEndpoint.reference addr = (1, out.endpoint))

def Native (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange)
    (s : Cpu) (effects : List Receipt) : Prop :=
  let plan := reference .linux ep c.replies
  effects = nativeTrace amd64 (scratch s) ep c ∧
    Corresponds amd64 (scratch s) ep c effects plan.effects ∧
    Safe .linux ep r .vacant 9 plan ∧ Transfer ep owner r plan.output ∧
    effects.length ≤ 5 ∧ (schedule ep c.replies).Nodup

/-- The public inputs are the endpoint, call layout and OS exchange.
The caller makes invocation timing, resource allocation and use of results
independent of secrets. Costs model scalar instructions on ordinary RAM
under the same public scheduling and cache context. -/
def Paired (g h : Grants) (flags otherFlags : Operation → Val) (ep : UDPEndpoint) (owner : Nat) (r : ResourceState)
    (c : Exchange) (s u t z : Cpu) (trace other : List Observation) (effects actual : List Receipt) : Prop :=
  Admissible g ep owner r c s ∧ Admissible h ep owner r c u ∧ layout ep s = layout ep u ∧
    Finished c flags s t trace effects ∧ Finished c otherFlags u z other actual

def requirements : Requirements where
  image := image
  reference := ∀ g ep owner r c flags s t trace effects,
    Admissible g ep owner r c s → Finished c flags s t trace effects →
    let out := (reference .linux ep c.replies).output
    t.regs.rax = out.status ∧ out.status = 0 ∧ inspect s t = resultView ep out
  abi := ∀ g ep owner r c flags s t trace effects,
    Admissible g ep owner r c s → Finished c flags s t trace effects → Preserved s t
  memorySafety := ∀ g ep owner r c flags s t trace effects,
    Admissible g ep owner r c s → Finished c flags s t trace effects → Storage s t trace
  termination := ∀ g ep owner r c flags s, Admissible g ep owner r c s →
    ∃ t trace effects, Finished c flags s t trace effects ∧ trace.length ≤ 175 ∧
      (∀ u more actual, Finished c flags s u more actual → u = t ∧ more = trace ∧ actual = effects) ∧
      ∀ mid pre used, Replay c flags s.rip (continuation s) s.regs.rsp s pre used mid →
        pre.length ≤ 175 ∧ TraceWithin s pre ∧
        ∃ suffix rest, trace = pre ++ suffix ∧ effects = used ++ rest ∧ Replay c flags s.rip (continuation s) s.regs.rsp mid suffix rest t
  concurrency :=
    (∀ g ep owner r c flags s, Admissible g ep owner r c s →
      ∀ mid pre used, Replay c flags s.rip (continuation s) s.regs.rsp s pre used mid →
      ∀ a, Peer s a → ∀ event ∈ pre, RaceFree a event) ∧
    (∀ g ep owner r c flags s t trace effects, Admissible g ep owner r c s →
      Finished c flags s t trace effects → ∀ a byte, Peer s a →
      Finished c flags (patch s a byte) (patch t a byte) trace effects) ∧
    (∀ g ep owner r c s (other : ResourceState), Admissible g ep owner r c s →
      (∀ h, c.replies.socket = .ok h → other.descriptors h.fd = r.descriptors h.fd) →
      (other.hasReference owner ↔ r.hasReference owner) → Admissible g ep owner other c s)
  publicTrace := ∀ g h flags otherFlags ep owner r c s u t z trace other effects actual,
    Paired g h flags otherFlags ep owner r c s u t z trace other effects actual → trace = other
  disclosure := ∀ g h flags otherFlags ep owner r c s u t z trace other effects actual,
    Paired g h flags otherFlags ep owner r c s u t z trace other effects actual →
    inspect s t = inspect u z ∧ t.regs.rax = z.regs.rax ∧ effects = actual
  timing := ∀ (cost : Observation → Nat) g h flags otherFlags ep owner r c s u t z trace other effects actual,
    Paired g h flags otherFlags ep owner r c s u t z trace other effects actual →
    (trace.map cost).sum = (other.map cost).sum
  effects := ∀ g ep owner r c flags s t trace effects,
    Admissible g ep owner r c s → Finished c flags s t trace effects → Native ep owner r c s effects


end Discv5.ShellOpen.X86_64.Linux
