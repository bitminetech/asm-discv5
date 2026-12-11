import Proofs.Discv5ShellSendRISCV64LinuxTrace

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D
open Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

def calleePreserved (s t : Machine) : Prop :=
  t.regs.get? .x1 = s.regs.get? .x1 ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧
  t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧
  t.regs.get? .x21 = s.regs.get? .x21 ∧ t.regs.get? .x22 = s.regs.get? .x22

structure PublicEq (s u : Machine) (socket other : Socket) (act next : Action) (c d : Completion) : Prop where
  addresses : publicAddresses s = publicAddresses u
  descriptor : socket.descriptor = other.descriptor
  family : socket.family = other.family
  shape : publicShape act = publicShape next
  error : c.error = d.error

def observedCalls (trace : List Observation) : List Call :=
  trace.filterMap fun observation => match observation with
    | .send _ _ call => some call
    | _ => none

def Delivered (table : DescriptorTable) (socket : Socket) (action : Action)
    (trace : List Observation) (effects : List Effect) : Prop :=
  observedCalls trace = effects.map Effect.call ∧
  match route .linux socket action with
  | .rejected _ => effects = [] ∧ Owns table socket ∧ pending .idle = none
  | .issue request => ∃ completion,
      decodedEffects socket effects = [(request, completion)] ∧
      NativeSend .linux socket .idle table (.outstanding request) table ∧
      NativeSend .linux socket (.outstanding request) table (.completed request completion) table ∧
      pending (.completed request completion) = none

/-- Each checked sockaddr instruction is a replay step, so a pause is
admitted before or after any child instruction. -/
def AllPrefixes : Prop :=
  ∀ place table socket action completion initial middle final before after first last,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    Replay place completion (pc initial) (link initial) initial before first middle →
    Replay place completion (pc initial) (link initial) middle after last final →
    final.regs.get? .PC = some (link initial) →
    (∀ a b, Peer place initial action a →
      Replay place completion (pc initial) (link initial) (patch initial a b) before first (patch middle a b) ∧
      Replay place completion (pc initial) (link initial) (patch middle a b) after last (patch final a b)) ∧
    (∀ fd replacement, PeerMayReplace socket fd →
      Delivered (replace table fd replacement) socket action (before ++ after) (first ++ last))

def requirements : Requirements where
  image := image
  reference := ∀ place table socket action completion initial final trace effects,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    Finished place completion initial final trace effects →
    ∃ event, encodeEvent place initial final event ∧
      Result .linux socket action (UInt64.ofBitVec (readGPR final (r 10))) event (decodedEffects socket effects)
  abi := ∀ place table socket action completion initial final trace effects,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    Finished place completion initial final trace effects →
    final.regs.get? .PC = some (link initial) ∧ calleePreserved initial final ∧
      Kept place initial initial final
  memorySafety := ∀ place table socket action completion initial final trace effects,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    Finished place completion initial final trace effects →
    (∀ observation ∈ trace, Granted place initial action observation) ∧ NonWriteMemory place initial final
  termination := ∀ place table socket action completion initial,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    ∃ final trace effects, Finished place completion initial final trace effects ∧ trace.length ≤ 82 ∧
      (∀ next more other, Finished place completion initial next more other →
        next = final ∧ more = trace ∧ other = effects) ∧
      ∀ middle before first, Replay place completion (pc initial) (link initial) initial before first middle →
        before.length ≤ 82
  concurrency := AllPrefixes
  publicTrace := ∀ left right table other socket second action next c d s t u v trace alt effects otherEffects,
    Entry left table socket action s → Entry right other second next u →
    EnvironmentReady socket action c → EnvironmentReady second next d →
    PublicEq s u socket second action next c d →
    Finished left c s t trace effects → Finished right d u v alt otherEffects →
    trace = alt ∧ t.regs.get? .PC = v.regs.get? .PC
  disclosure := ∀ left right table other socket second action next c d s t u v trace alt effects otherEffects,
    Entry left table socket action s → Entry right other second next u →
    EnvironmentReady socket action c → EnvironmentReady second next d →
    PublicEq s u socket second action next c d →
    Finished left c s t trace effects → Finished right d u v alt otherEffects →
    readGPR t (r 10) = readGPR v (r 10) ∧
      ∃ event, encodeEvent left s t event ∧ encodeEvent right u v event ∧
        NonWriteMemory left s t ∧ NonWriteMemory right u v
  timing := ∀ (cost : Observation → Nat) left right table other socket second action next c d s t u v trace alt effects otherEffects,
    Entry left table socket action s → Entry right other second next u →
    EnvironmentReady socket action c → EnvironmentReady second next d →
    PublicEq s u socket second action next c d →
    Finished left c s t trace effects → Finished right d u v alt otherEffects →
    (trace.map cost).sum = (alt.map cost).sum
  effects := ∀ place table socket action completion initial final trace effects,
    Entry place table socket action initial → EnvironmentReady socket action completion →
    Finished place completion initial final trace effects → Delivered table socket action trace effects

end Discv5.ShellSend.RISCV64.Linux
