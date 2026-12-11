import Proofs.Discv5ShellReceiveX86_64LinuxLocal

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)

structure AccessWithin (s : Cpu) (obs : Discv5.Action.X86_64.Access) : Prop where
  reads : ∀ p n, obs.read = some (p,n) → ∀ i < n, Reads s (p + BitVec.ofNat 64 i)
  writes : ∀ p n, obs.write = some (p,n) → ∀ i < n, Writes s (p + BitVec.ofNat 64 i)

theorem AccessWithin.granted {g table socket deadline s} {obs : Discv5.Action.X86_64.Access}
    (entry : Entry g table socket deadline s) (inside : AccessWithin s obs) :
    (∀ p n, obs.read = some (p,n) → ∀ i < n,
      g.readable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true) ∧
    (∀ p n, obs.write = some (p,n) → ∀ i < n,
      g.writable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true) :=
  ⟨fun p n read i within => entry.readGrant _ (inside.reads p n read i within),
    fun p n write i within => entry.writeGrant _ (inside.writes p n write i within)⟩

structure PollArea (s trap : Cpu) : Prop where
  descriptor : ∀ i < 4, Reads s (trap.regs.rdi + BitVec.ofNat 64 i)
  events : ∀ i < 2, Reads s (trap.regs.rdi + 4 + BitVec.ofNat 64 i)
  revents : ∀ i < 2, Writes s (trap.regs.rdi + 6 + BitVec.ofNat 64 i)
  timeoutSeconds : trap.regs.rdx ≠ 0 → ∀ i < 8,
    Reads s (trap.regs.rdx + BitVec.ofNat 64 i) ∧ Writes s (trap.regs.rdx + BitVec.ofNat 64 i)
  timeoutNanos : trap.regs.rdx ≠ 0 → ∀ i < 8,
    Reads s (trap.regs.rdx + 8 + BitVec.ofNat 64 i) ∧ Writes s (trap.regs.rdx + 8 + BitVec.ofNat 64 i)

structure RecvArea (s trap : Cpu) : Prop where
  payload : ∀ i < packetCapacity, (eventRegion s).Contains (trap.regs.rsi + BitVec.ofNat 64 i)
  sender : ∀ i < senderCapacity, Writes s (trap.regs.r8 + BitVec.ofNat 64 i)
  inLength : ∀ i < 4, Reads s (trap.regs.r9 + BitVec.ofNat 64 i)
  outLength : ∀ i < 4, Writes s (trap.regs.r9 + BitVec.ofNat 64 i)

theorem pollArea_of_arguments {g table socket deadline s p} (e : Entry g table socket deadline s)
    (descriptor : p.regs.rdi = s.regs.rsp - 216 + 136)
    (timeout : p.regs.rdx = 0 ∨ p.regs.rdx = s.regs.rsp - 216 + 144) :
    PollArea s p := by
  have localByte (offset i : Nat) (fit : offset + i < 216) :
      (frame s.regs.rsp).Contains (s.regs.rsp - 216 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) :=
    stack_span e (by decide) fit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i fit
    rw [descriptor]
    exact .inl (localByte 136 i (by omega))
  · intro i fit
    rw [descriptor, BitVec.add_assoc (s.regs.rsp - 216)]
    exact .inl (localByte 140 i (by omega))
  · intro i fit
    rw [descriptor, BitVec.add_assoc (s.regs.rsp - 216)]
    exact .inl (localByte 142 i (by omega))
  · intro nonnull i fit
    rw [timeout.resolve_left nonnull]
    exact ⟨.inl (localByte 144 i (by omega)), .inl (localByte 144 i (by omega))⟩
  · intro nonnull i fit
    rw [timeout.resolve_left nonnull, BitVec.add_assoc (s.regs.rsp - 216)]
    exact ⟨.inl (localByte 152 i (by omega)), .inl (localByte 152 i (by omega))⟩

theorem recvArea_of_arguments {g table socket deadline s p} (e : Entry g table socket deadline s)
    (payload : p.regs.rsi = s.regs.rdx + 56)
    (sender : p.regs.r8 = s.regs.rsp - 216)
    (length : p.regs.r9 = s.regs.rsp - 216 + 128) :
    RecvArea s p := by
  have capacity : packetCapacity = 1280 := rfl
  have senderCapacityWord : senderCapacity = 128 := rfl
  have lengthByte (i : Nat) (fit : i < 4) :
      (frame s.regs.rsp).Contains (p.regs.r9 + BitVec.ofNat 64 i) := by
    rw [length]
    exact stack_span e (width := 216) (off := 128) (by decide) (by omega)
  refine ⟨?_, ?_, fun i fit => .inl (lengthByte i fit), fun i fit => .inl (lengthByte i fit)⟩
  · intro i fit
    rw [payload, BitVec.add_assoc]
    change (eventRegion s).Contains (s.regs.rdx + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) (by change 56+i < 1336; omega)
  · intro i fit
    rw [sender]
    left
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      stack_span e (width := 216) (off := 0) (i := i) (by decide) (by omega)

def ReadsSpan (s : Cpu) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, Reads s (p + BitVec.ofNat 64 i)

def WritesSpan (s : Cpu) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, Writes s (p + BitVec.ofNat 64 i)

def FetchWithin (s : Cpu) (pc : Val) (n : Nat) : Prop :=
  ∀ i < n, Code s (pc + BitVec.ofNat 64 i)

def Observation.Within (s : Cpu) : Observation → Prop
  | .user obs | .endpoint obs =>
    FetchWithin s obs.pc obs.width ∧ AccessWithin s obs
  | .clock obs =>
    FetchWithin s obs.pc obs.width ∧
      (∀ p n, obs.read = some (p, n) → ReadsSpan s p n) ∧
      (∀ a ∈ obs.kernelWrites, Writes s a)
  | .poll pc call =>
    FetchWithin s pc 2 ∧ ReadsSpan s call.fds 4 ∧ ReadsSpan s (call.fds + 4) 2 ∧
      WritesSpan s (call.fds + 6) 2 ∧
      (call.timeout ≠ 0 → ReadsSpan s call.timeout 8 ∧ ReadsSpan s (call.timeout+8) 8 ∧
        WritesSpan s call.timeout 8 ∧ WritesSpan s (call.timeout+8) 8)
  | .recv pc call =>
    FetchWithin s pc 2 ∧
      (∀ i < packetCapacity, (eventRegion s).Contains (call.buffer + BitVec.ofNat 64 i)) ∧
      WritesSpan s call.sender senderCapacity ∧ ReadsSpan s call.lengthWord 4 ∧
      WritesSpan s call.lengthWord 4

def TraceWithin (s : Cpu) (trace : List Observation) : Prop :=
  ∀ obs ∈ trace, obs.Within s

theorem TraceWithin.append {s : Cpu} {a b : List Observation}
    (first : TraceWithin s a) (second : TraceWithin s b) : TraceWithin s (a ++ b) := by
  intro obs h
  rw [List.mem_append] at h
  exact h.elim (first obs) (second obs)

theorem TraceWithin.single {s : Cpu} {obs : Observation} (inside : obs.Within s) :
    TraceWithin s [obs] := by
  intro item contains
  simpa only [List.mem_singleton.mp contains] using inside

theorem AccessWithin.noData {s : Cpu} {obs : Access}
    (rd : obs.read = none) (wr : obs.write = none) : AccessWithin s obs := by
  constructor <;> simp_all

theorem AccessWithin.readOnly {s : Cpu} {obs : Access} {p : Val} {n : Nat}
    (rd : obs.read = some (p,n)) (wr : obs.write = none)
    (span : ReadsSpan s p n) : AccessWithin s obs := by
  constructor
  · intro a k r j fit
    rw [rd] at r
    cases r
    exact span j fit
  · simp [wr]

theorem AccessWithin.writeOnly {s : Cpu} {obs : Access} {p : Val} {n : Nat}
    (rd : obs.read = none) (wr : obs.write = some (p,n))
    (span : WritesSpan s p n) : AccessWithin s obs := by
  constructor
  · simp [rd]
  · intro a k w j fit
    rw [wr] at w
    cases w
    exact span j fit

theorem poll_within {s trap : Cpu} (code : FetchWithin s trap.rip 2) (area : PollArea s trap) :
    (Observation.poll trap.rip (pollCall trap)).Within s := by
  exact ⟨code, area.descriptor, area.events, area.revents, fun nz =>
    ⟨fun j h => (area.timeoutSeconds nz j h).1, fun j h => (area.timeoutNanos nz j h).1,
     fun j h => (area.timeoutSeconds nz j h).2, fun j h => (area.timeoutNanos nz j h).2⟩⟩

theorem recv_within {s trap : Cpu} (code : FetchWithin s trap.rip 2) (area : RecvArea s trap) :
    (Observation.recv trap.rip (recvCall trap)).Within s :=
  ⟨code, area.payload, area.sender, area.inLength, area.outLength⟩

theorem parent_fetch_within {g table socket deadline s p} (e : Entry g table socket deadline s)
    {slot : Slot} {length : Nat} (pc : p = pcAt s.rip slot)
    (fit : offsets[slot.val]! + length ≤ image.length) : FetchWithin s p length := by
  intro i within
  subst p
  left
  rw [pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in e.codeValid (by change _ < image.length; omega)

end Discv5.ShellReceive.X86_64.Linux
