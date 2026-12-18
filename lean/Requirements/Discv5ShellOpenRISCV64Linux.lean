import Proofs.Discv5ShellOpenRISCV64LinuxRace

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)

/-- A fresh or released context and one exclusive invocation. All OS
requests complete synchronously. The environment supplies fresh descriptor
identities, replies for issued requests, and valid bytes on successful
getsockname. It cannot re-enter on the leased resources. -/
def Admissible (place : Placement) (ep : UDPEndpoint) (owner : Nat) (r : ResourceState)
    (c : Exchange) (s : Machine) : Prop :=
  Entry place ep s ∧ Available ep owner r c ∧ NameBytes place s c ∧ ∃ rf, agrees s rf

def Preserved (place : Placement) (s t : Machine) : Prop :=
  t.regs.get? .PC = some (link s) ∧ GPR.a0.read t = some 0 ∧
    GPR.stack.read t = some (sp s) ∧
    (∀ i : Fin 7, (savedRegister i).read t = (savedRegister i).read s) ∧
    Kept place s s t

def Storage (place : Placement) (s t : Machine) (trace : List Observation) : Prop :=
  TraceWithin place s trace ∧ Tail place s t ∧
    ∀ p, ¬WritableBacking place s p → t.mem[p.toNat]? = s.mem[p.toNat]?

def Transfer (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (out : Output) : Prop :=
  ∃ final, Published .linux ep r final out ∧
    out.context.slot = Discv5.ShellClose.Linux.slot final.socket ∧
    Owns (install .linux owner r final).descriptors final.socket ∧ final.reference .linux = false ∧
    out.status = 0 ∧ out.kind = 6 ∧ out.size = 56 ∧
    (out.error ≠ 0 → out.endpoint = Discv5.ENREndpoint.Endpoint.empty) ∧
    (out.error = 0 → ∃ h addr, final = .live h ∧ out.context = liveContext .linux h ∧
      Fresh .linux r h ∧ LocalAddress ep addr ∧ Discv5.ShellEndpoint.reference addr = (1, out.endpoint))

def Native (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange)
    (s : Machine) (effects : List Receipt) : Prop :=
  let plan := reference .linux ep c.replies
  effects = nativeTrace generic (scratch s) ep c ∧
    Corresponds generic (scratch s) ep c effects plan.effects ∧
    Safe .linux ep r .vacant 9 plan ∧ Transfer ep owner r plan.output ∧
    effects.length ≤ 5 ∧ (schedule ep c.replies).Nodup

/-- The public inputs are the endpoint, call layout and OS exchange.
The caller makes invocation timing, resource allocation and use of results
independent of secrets. Costs model scalar instructions on ordinary RAM
under the same public scheduling and cache context. -/
def Paired (place otherPlace : Placement) (ep : UDPEndpoint) (owner : Nat) (r : ResourceState)
    (c : Exchange) (s u t z : Machine) (trace other : List Observation) (effects actual : List Receipt) : Prop :=
  Admissible place ep owner r c s ∧ Admissible otherPlace ep owner r c u ∧ layout ep s = layout ep u ∧
    Finished place c s t trace effects ∧ Finished otherPlace c u z other actual

def requirements : Requirements where
  image := image
  reference := ∀ place ep owner r c s t trace effects,
    Admissible place ep owner r c s → Finished place c s t trace effects →
    let out := (reference .linux ep c.replies).output
    GPR.a0.read t = some out.status ∧ out.status = 0 ∧ inspect place s t = resultView ep out
  abi := ∀ place ep owner r c s t trace effects,
    Admissible place ep owner r c s → Finished place c s t trace effects → Preserved place s t
  memorySafety := ∀ place ep owner r c s t trace effects,
    Admissible place ep owner r c s → Finished place c s t trace effects → Storage place s t trace
  termination := ∀ place ep owner r c s, Admissible place ep owner r c s →
    ∃ t trace effects, Finished place c s t trace effects ∧ trace.length ≤ 180 ∧
      (∀ u more actual, Finished place c s u more actual → u = t ∧ more = trace ∧ actual = effects) ∧
      ∀ mid pre used, Replay place c s s pre used mid →
        pre.length ≤ 180 ∧ TraceWithin place s pre ∧
        ∃ suffix rest, trace = pre ++ suffix ∧ effects = used ++ rest ∧ Replay place c s mid suffix rest t
  concurrency :=
    (∀ place ep owner r c s, Admissible place ep owner r c s →
      ∀ mid pre used, Replay place c s s pre used mid →
      ∀ a, Peer place s a → ∀ event ∈ pre, RaceFree place a event) ∧
    (∀ place ep owner r c s t trace effects, Admissible place ep owner r c s →
      Finished place c s t trace effects → ∀ a byte, Peer place s a →
      Finished place c (patch s a byte) (patch t a byte) trace effects) ∧
    (∀ place ep owner r c s (other : ResourceState), Admissible place ep owner r c s →
      (∀ h, c.replies.socket = .ok h → other.descriptors h.fd = r.descriptors h.fd) →
      (other.hasReference owner ↔ r.hasReference owner) → Admissible place ep owner other c s)
  publicTrace := ∀ place otherPlace ep owner r c s u t z trace other effects actual,
    Paired place otherPlace ep owner r c s u t z trace other effects actual → trace = other
  disclosure := ∀ place otherPlace ep owner r c s u t z trace other effects actual,
    Paired place otherPlace ep owner r c s u t z trace other effects actual →
    inspect place s t = inspect otherPlace u z ∧ GPR.a0.read t = GPR.a0.read z ∧ effects = actual
  timing := ∀ (cost : Observation → Nat) place otherPlace ep owner r c s u t z trace other effects actual,
    Paired place otherPlace ep owner r c s u t z trace other effects actual →
    (trace.map cost).sum = (other.map cost).sum
  effects := ∀ place ep owner r c s t trace effects,
    Admissible place ep owner r c s → Finished place c s t trace effects → Native ep owner r c s effects


end Discv5.ShellOpen.RISCV64.Linux
