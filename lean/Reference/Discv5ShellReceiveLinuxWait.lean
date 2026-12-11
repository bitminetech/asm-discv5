import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.LinuxWait

open Discv5.ShellReceive

def nsPerMs : Nat := 1000000
def nsPerSec : Nat := 1000000000
def ktimeMax : Nat := 2 ^ 63 - 1

def relativeNs (deadline : UInt64) (first : ClockSample) : Nat :=
  remaining deadline first.encoded * nsPerMs

/-- Positive raw ppoll adds the relative timeout to the host monotonic
timespec. Conversion of the sum saturates on reaching KTIME_SEC_MAX seconds.
An unarmed timeout, including a null pointer, is modeled by the caller's
explicit wait request rather than by choosing a large ktime. -/
def expiry (entryHostNs intervalNs : Nat) : Nat :=
  let absolute := entryHostNs + intervalNs
  if absolute / nsPerSec ≥ ktimeMax / nsPerSec then ktimeMax else absolute

def Saturated (entryHostNs intervalNs : Nat) : Prop :=
  (entryHostNs + intervalNs) / nsPerSec ≥ ktimeMax / nsPerSec

/-- The scope is a live kernel that preserves the stable namespace-to-host
mapping of its monotonic clock and returns the actual native clock sample.
A namespace may have a nonzero offset, so a cap in visible clock units would
cut off some otherwise reachable deadlines. -/
structure Samples where
  firstHostNs : Nat
  firstVisibleNs : Nat
  waitEntryHostNs : Nat
  timerHostNs : Nat
  secondHostNs : Nat
  secondVisibleNs : Nat
  entryAfterRead : firstHostNs ≤ waitEntryHostNs
  sampledAfterTimer : timerHostNs ≤ secondHostNs
  sameOffset : firstVisibleNs + secondHostNs = secondVisibleNs + firstHostNs

def Samples.Reads (samples : Samples) (first second : ClockSample) : Prop :=
  ∃ a b : UInt64,
    first = .sampled a ∧ second = .sampled b ∧
    a.toNat = samples.firstVisibleNs / nsPerMs ∧
    b.toNat = samples.secondVisibleNs / nsPerMs

/-- A zero-duration wait may return immediately. For a positive finite
request, a zero result says its effective native timer expired. This premise
does not promise that a saturated timer is delivered. -/
def Samples.TimerFired (samples : Samples) (intervalNs : Nat) : Prop :=
  expiry samples.waitEntryHostNs intervalNs ≤ samples.timerHostNs

theorem unsaturated_expiry_reaches
    {samples : Samples} {deadline : UInt64} {first second : ClockSample}
    (reads : samples.Reads first second)
    (ahead : first.encoded.toNat < deadline.toNat)
    (fired : samples.TimerFired (relativeNs deadline first))
    (normal : ¬ Saturated samples.waitEntryHostNs (relativeNs deadline first)) :
    deadline.toNat ≤ second.encoded.toNat := by
  obtain ⟨a, b, rfl, rfl, ha, hb⟩ := reads
  simp only [ClockSample.encoded] at ahead ⊢
  unfold Samples.TimerFired expiry at fired
  unfold Saturated at normal
  rw [if_neg normal] at fired
  change samples.waitEntryHostNs + (deadline.toNat - a.toNat) * nsPerMs ≤ samples.timerHostNs at fired
  have he := samples.entryAfterRead
  have ht := samples.sampledAfterTimer
  have ho := samples.sameOffset
  unfold nsPerMs at ha hb fired
  omega

theorem early_expiry_is_saturated
    {samples : Samples} {deadline : UInt64} {first second : ClockSample}
    (reads : samples.Reads first second)
    (ahead : first.encoded.toNat < deadline.toNat)
    (fired : samples.TimerFired (relativeNs deadline first))
    (early : second.encoded.toNat < deadline.toNat) :
    Saturated samples.waitEntryHostNs (relativeNs deadline first) := by
  unfold Saturated
  apply Nat.not_lt.mp
  intro normal
  exact (Nat.not_lt.mpr (unsaturated_expiry_reaches reads ahead fired (Nat.not_le.mpr normal))) early

/-- Synchronous interactions advance one operation at a time. The unarmed
poll has no normal timer completion. It may wait indefinitely, or a readiness
event or native error can complete it. -/
inductive Phase
  | firstClock
  | waiting (interval : Interval)
  | confirmClock
  | receiving
  | returned (event : Event)

inductive Step (socket : Socket) (deadline : UInt64) : Phase → Phase → Prop where
  | firstClock (sample : ClockSample) : Step socket deadline .firstClock
      (.waiting (.finite (remaining deadline sample.encoded)))
  | noWaitTimeout : Step socket deadline (.waiting (.finite 0)) (.returned (.idle 0))
  | positiveTimeout {ms : Nat} (positive : 0 < ms) :
      Step socket deadline (.waiting (.finite ms)) .confirmClock
  | completedDeadline {tick : UInt64} (arrived : deadline.toNat ≤ tick.toNat) :
      Step socket deadline .confirmClock (.returned (.idle 0))
  | unavailableTimer {tick : UInt64} (stillAhead : tick.toNat < deadline.toNat) :
      Step socket deadline .confirmClock (.waiting .infinite)
  | ready {interval : Interval} {bits : UInt16}
      (reported : (PollReply.signaled bits).Valid .linux ⟨socket, interval⟩) :
      Step socket deadline (.waiting interval) .receiving
  | pollError {interval : Interval} {errno : UInt32} (native : validError .linux errno) :
      Step socket deadline (.waiting interval) (.returned (.idle (UInt64.ofNat errno.toNat)))
  | recv (reply : ReceiveReply) (native : reply.Valid .linux ⟨socket, packetCapacity, senderCapacity⟩) :
      Step socket deadline .receiving
        (.returned (received .linux ⟨socket, packetCapacity, senderCapacity⟩ reply))

def Phase.rank : Phase → Nat
  | .firstClock => 5
  | .waiting (.finite _) => 4
  | .confirmClock => 3
  | .waiting .infinite => 2
  | .receiving => 1
  | .returned _ => 0

theorem step_decreases {socket deadline before after}
    (step : Step socket deadline before after) : after.rank < before.rank := by
  cases step with
  | @ready interval _ _ => cases interval <;> simp [Phase.rank]
  | @pollError interval _ _ => cases interval <;> simp [Phase.rank]
  | _ => simp [Phase.rank]

end Discv5.ShellReceive.LinuxWait
