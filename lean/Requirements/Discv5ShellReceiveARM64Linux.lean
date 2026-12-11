import Proofs.Discv5ShellReceiveARM64LinuxTraceSafety
import Proofs.Discv5ShellReceiveARM64LinuxSafety

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

def Preserved (s t : State) : Prop :=
  ReturnedABI s t ∧ ambient t = ambient s ∧
    ∀ r : BitVec 5, r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Paired (s u t v : State) (trace other : List Observation) (effects alternate : List Effect) : Prop :=
  PublicView (eventStorage s).Contains s u ∧ PublicEffects effects alternate ∧
    Finished s t trace effects ∧ Finished u v other alternate

def Concurrency : Prop :=
  (∀ table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects → Finished s t trace effects →
    ∀ a byte, Peer s a → s.mem.canWrite a 1 = true →
      Finished (patch s a byte) (patch t a byte) trace effects) ∧
  (∀ table socket deadline s (native : Exchange socket deadline), Entry table socket deadline s →
    ∃ t trace effects, Finished s t trace effects ∧ native.Accepts effects ∧
      ∀ mid pre used rest, Prefix s mid pre used → effects = used ++ rest →
        ∀ a byte, Peer s a → s.mem.canWrite a 1 = true →
          Prefix (patch s a byte) (patch mid a byte) pre used) ∧
  (∀ table socket deadline s fd identity, Entry table socket deadline s →
    fd ≠ socket.descriptor → Entry (fun k => if k = fd then identity else table k) socket deadline s)

def PendingBehavior : Prop :=
  (∀ table socket deadline s (clock : Completion), Entry table socket deadline s →
    ∃ p trace, Replay s s trace [.clock clock] p ∧ Cursor s p pollSlot ∧
      TraceWithin s trace ∧ trace.length ≤ 47 ∧
      pollCall p = ⟨73, localBase s + 200, 1, localBase s + 208, 0, 8,
        socket.descriptor.toBitVec.truncate 32, 1,
        some (timeoutSeconds (BitVec.ofNat 64 (requestedMillis deadline clock)),
          timeoutNanoseconds (BitVec.ofNat 64 (requestedMillis deadline clock)))⟩) ∧
  (∀ table socket deadline s (first : Completion) (primary : PollCompletion),
    Entry table socket deadline s →
    PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary →
    0 < requestedMillis deadline first →
    primary.reply = .timedOut → ∀ second (receipt : ConfirmReceipt deadline first second),
    (observedClock second.reply).encoded.toNat < deadline.toNat →
    ∃ p trace call, Replay s s trace [.clock first, .poll call primary, .clock second] p ∧
      Cursor s p pollSlot ∧ TraceWithin s trace ∧ trace.length ≤ 87 ∧ (pollCall p).timeout = 0 ∧
      LinuxWait.Saturated receipt.samples.waitEntryHostNs
        (LinuxWait.relativeNs deadline (observedClock first.reply)))

def requirements : Requirements where
  image := image
  reference := ∀ table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects → Finished s t trace effects →
    t.readReg64 .x0 = 0 ∧ EventImage s t native.delivery.event ∧
    (native.delivery.event = .idle 0 → ∃ clock : Completion, ∃ value,
      clock.reply = .time value ∧ deadline.toNat ≤ (observedClock clock.reply).encoded.toNat ∧
      (clock = native.first ∨ native.waits.secondClock = some clock))
  abi := ∀ table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects → Finished s t trace effects → Preserved s t
  memorySafety := ∀ table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects → Finished s t trace effects →
    TraceWithin s trace ∧ Frame s t
  termination :=
    (∀ table socket deadline s (native : Exchange socket deadline), Entry table socket deadline s →
      ∃ t trace effects, Finished s t trace effects ∧ native.Accepts effects ∧ trace.length ≤ 183 ∧
        (∀ u other actual, native.Accepts actual → Finished s u other actual →
          u = t ∧ other = trace ∧ actual = effects) ∧
        (∀ mid pre used rest, Prefix s mid pre used → effects = used ++ rest →
          pre.length ≤ 183 ∧ TraceWithin s pre)) ∧ PendingBehavior
  concurrency := Concurrency
  publicTrace := ∀ table socket deadline s u t v trace other effects alternate (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate → trace = other
  disclosure := ∀ table socket deadline s u t v trace other effects alternate (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate → PublicView (eventStorage s).Contains t v
  timing := ∀ (cost : Observation → Nat) table socket deadline s u t v trace other effects alternate
    (native : Exchange socket deadline), Entry table socket deadline s → native.Accepts effects →
    Paired s u t v trace other effects alternate → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ table socket deadline s t trace effects (native : Exchange socket deadline),
    Entry table socket deadline s → native.Accepts effects → Finished s t trace effects →
      Owns table socket ∧ native.Accepts effects ∧ effects.length ≤ 5

end Discv5.ShellReceive.ARM64.Linux
