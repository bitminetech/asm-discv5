import Proofs.Discv5ShellReceiveRISCV64LinuxDeliver
import Proofs.Discv5ShellReceiveRISCV64LinuxPeerCut
import Proofs.Discv5ShellReceiveRISCV64LinuxPending
import Proofs.Discv5ShellReceiveRISCV64LinuxSafety

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion)

def Exchange.Accepts {socket : Socket} {deadline : UInt64}
    (exchange : Exchange socket deadline) (effects : List Effect) : Prop :=
  effects.map Effect.input = exchange.inputs

def Preserved (s t : Machine) (original : Registers) : Prop :=
  t.regs.get? .PC = some (link s) ∧ GPR.a0.read t = some 0 ∧
  GPR.stack.read t = some (sp s) ∧
  (∀ i : Fin 7, (savedRegister i).read t = some (original (savedRegister i))) ∧
  (∀ r, localRegisters r = false → t.regs.get? r = s.regs.get? r) ∧
  t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧ t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

def Paired (place : Placement) (s u t v : Machine)
    (trace other : List Observation) (effects alternate : List Effect) : Prop :=
  PublicView (EventBacking place s) s u ∧ PublicInputs (effects.map Effect.input) (alternate.map Effect.input) ∧
    Finished place s t trace effects ∧ Finished place u v other alternate

def Concurrency : Prop :=
  (∀ place table socket deadline s original t trace effects (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Finished place s t trace effects → ∀ a byte, Peer place s a →
      Finished place (patch s a byte) (patch t a byte) trace effects) ∧
  (∀ place table socket deadline s original (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original →
    ∃ t trace effects, Finished place s t trace effects ∧ native.Accepts effects ∧
      ∀ mid pre used rest, Prefix place s mid pre used → effects.map Effect.input = used.map Effect.input ++ rest →
        ∀ a byte, Peer place s a → ∃ suffix, trace = pre ++ suffix ∧
          Prefix place (patch s a byte) (patch mid a byte) pre used ∧
          Suffix place (patch s a byte) (patch mid a byte) suffix (patch t a byte)) ∧
  (∀ place table socket deadline s fd identity, Entry place table socket deadline s →
    fd ≠ socket.descriptor → Entry place (fun k => if k = fd then identity else table k) socket deadline s)

def NativeEffects (place : Placement) (s : Machine) {socket : Socket} {deadline : UInt64}
    (native : Exchange socket deadline) (effects : List Effect) : Prop :=
  ∃ before after trap,
    PollArguments place s socket trap (some (timerWords (requestedMillis deadline native.first))) ∧
    WaitEffects place s trap before native.waits ∧
    DeliveryEffects (place := place) (initial := s) before after native.delivery ∧ effects = after.effects

def requirements : Requirements where
  image := image
  reference := ∀ place table socket deadline s original t trace effects (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Finished place s t trace effects →
    GPR.a0.read t = some 0 ∧ EventImage place s t native.delivery.event ∧
    (native.delivery.event = .idle 0 → ∃ clock : ClockCompletion, ∃ value,
      clock.reply = .time value ∧ deadline.toNat ≤ (observedClock clock.reply).encoded.toNat ∧
      (clock = native.first ∨ native.waits.secondClock = some clock))
  abi := ∀ place table socket deadline s original t trace effects (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Finished place s t trace effects → Preserved s t original
  memorySafety := ∀ place table socket deadline s original t trace effects (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Finished place s t trace effects → TraceWithin place s trace ∧
      (∀ p, ¬WritableBacking place s p → t.mem[p.toNat]? = s.mem[p.toNat]?)
  termination :=
    (∀ place table socket deadline s original (native : Exchange socket deadline),
      Entry place table socket deadline s → agrees s original →
      ∃ t trace effects, Finished place s t trace effects ∧ native.Accepts effects ∧ trace.length ≤ 206 ∧
        (∀ u other actual, native.Accepts actual → Finished place s u other actual →
          u = t ∧ other = trace ∧ actual = effects) ∧
        (∀ mid pre used rest, Prefix place s mid pre used →
          effects.map Effect.input = used.map Effect.input ++ rest → pre.length ≤ 206 ∧ TraceWithin place s pre)) ∧
      PendingBehavior
  concurrency := Concurrency
  publicTrace := ∀ place table socket deadline s original u t v trace other effects alternate
      (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Paired place s u t v trace other effects alternate → trace = other
  disclosure := ∀ place table socket deadline s original u t v trace other effects alternate
      (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Paired place s u t v trace other effects alternate → PublicView (EventBacking place s) t v
  timing := ∀ (cost : Observation → Nat) place table socket deadline s original u t v trace other effects alternate
      (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Paired place s u t v trace other effects alternate → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ place table socket deadline s original t trace effects (native : Exchange socket deadline),
    Entry place table socket deadline s → agrees s original → native.Accepts effects →
    Finished place s t trace effects →
      Owns table socket ∧ native.Accepts effects ∧ effects.length ≤ 5 ∧ NativeEffects place s native effects

end Discv5.ShellReceive.RISCV64.Linux
