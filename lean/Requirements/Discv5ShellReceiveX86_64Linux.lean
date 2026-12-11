import Proofs.Discv5ShellReceiveX86_64LinuxPublicLockstep
import Proofs.Discv5ShellReceiveX86_64LinuxCommute
import Proofs.Discv5ShellReceiveX86_64LinuxAmbient

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (ClockCompletion Grants)

def Exchange.Accepts {socket deadline} (native : Exchange socket deadline) (effects : List Effect) : Prop :=
  ∃ specified, native.Effects specified ∧ specified.map Effect.receipt = effects.map Effect.receipt

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.flags.df = s.flags.df ∧ Ambient s t ∧
  ∀ k < 6, t.regs.get (Discv5.Bucket.X86_64.spillRegister k) =
    s.regs.get (Discv5.Bucket.X86_64.spillRegister k)

def outputHidden (s : Cpu) (a : Val) : Bool :=
  decide ((eventRegion s).base.toNat ≤ a.toNat ∧ a.toNat < (eventRegion s).base.toNat + (eventRegion s).size)

def PublicEq (s u : Cpu) : Prop :=
  erase (outputHidden s) s = erase (outputHidden s) u

def Paired (s u t v : Cpu) (trace other : List Observation) (effects alternate : List Effect) : Prop :=
  PublicEq s u ∧ EffectsMatch effects alternate ∧ Finished s t trace effects ∧ Finished u v other alternate

def Concurrency : Prop :=
  (∀ g table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects → Finished s t trace effects →
    ∀ a byte, Peer s a → g.writable a → canonical a = true →
      Finished (patch s a byte) (patch t a byte) trace effects) ∧
  (∀ g table socket deadline s (native : Exchange socket deadline), Entry g table socket deadline s →
    ∃ t trace effects, Finished s t trace effects ∧ native.Effects effects ∧
      ∀ mid pre used rest, Prefix s mid pre used → effects = used ++ rest →
        ∀ a byte, Peer s a → g.writable a → canonical a = true →
          Prefix (patch s a byte) (patch mid a byte) pre used) ∧
  (∀ g table socket deadline s fd identity, Entry g table socket deadline s →
    fd ≠ socket.descriptor → Entry g (fun k => if k = fd then identity else table k) socket deadline s)

def PendingBehavior : Prop :=
  (∀ g table socket deadline s (clock : ClockCompletion), Entry g table socket deadline s →
    (∃ value, clock.reply = .time value) →
    ∃ p trace, Replay s.rip (continuation s) s.regs.rsp s trace [.clock clock] p ∧ PendingPoll s p ∧
      TraceWithin s trace ∧ trace.length ≤ 49 ∧ (pollCall p).timeout ≠ 0) ∧
  (∀ g table socket deadline s (first : ClockCompletion) (primary : PollCompletion),
    Entry g table socket deadline s →
    PollReceipt ⟨socket, .finite (remaining deadline (observedClock first.reply).encoded)⟩ primary →
    0 < remaining deadline (observedClock first.reply).encoded →
    primary.reply = .timedOut → ∀ second (receipt : ConfirmReceipt deadline first second),
    (observedClock second.reply).encoded.toNat < deadline.toNat →
    ∃ p trace call, Replay s.rip (continuation s) s.regs.rsp s trace [.clock first, .poll call primary, .clock second] p ∧
      PendingPoll s p ∧ TraceWithin s trace ∧ trace.length ≤ 88 ∧ (pollCall p).timeout = 0 ∧
      LinuxWait.Saturated receipt.samples.waitEntryHostNs
        (LinuxWait.relativeNs deadline (observedClock first.reply)))

def requirements : Requirements where
  image := image
  reference := ∀ g table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects → Finished s t trace effects →
    t.regs.rax = 0 ∧ EventImage s t native.result.event ∧
    (native.result.event = .idle 0 → ∃ clock : ClockCompletion, ∃ value,
      clock.reply = .time value ∧ deadline.toNat ≤ (observedClock clock.reply).encoded.toNat ∧
      (clock = native.first ∨ native.waits.secondClock = some clock))
  abi := ∀ g table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects → Finished s t trace effects → Preserved s t
  memorySafety := ∀ g table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects → Finished s t trace effects →
    TraceWithin s trace ∧ Frame s t ∧
      (∀ a, Code s a → g.executable a ∧ canonical a = true) ∧
      (∀ a, Reads s a → g.readable a ∧ canonical a = true) ∧
      (∀ a, Writes s a → g.writable a ∧ canonical a = true)
  termination :=
    (∀ g table socket deadline s (native : Exchange socket deadline), Entry g table socket deadline s →
      ∃ t trace effects, Finished s t trace effects ∧ native.Effects effects ∧ trace.length ≤ 171 ∧
        (∀ u other actual, native.Accepts actual → Finished s u other actual →
          u = t ∧ other = trace ∧ actual = effects) ∧
        (∀ mid pre used rest, Prefix s mid pre used → effects = used ++ rest →
          pre.length ≤ 171 ∧ TraceWithin s pre)) ∧ PendingBehavior
  concurrency := Concurrency
  publicTrace := ∀ g table socket deadline s u t v trace other effects alternate (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate → trace = other
  disclosure := ∀ g table socket deadline s u t v trace other effects alternate (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate →
      erase (outputHidden s) t = erase (outputHidden s) v
  timing := ∀ (cost : Observation → Nat) g table socket deadline s u t v trace other effects alternate (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ g table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry g table socket deadline s → native.Accepts effects → Finished s t trace effects →
      Owns table socket ∧ native.Effects effects ∧ effects.length ≤ 5

end Discv5.ShellReceive.X86_64.Linux
