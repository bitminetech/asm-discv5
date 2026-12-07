import Proofs.Discv5ShellSockaddrARM64Bytes
import Requirements.Discv5ShellSockaddrARM64Linux

namespace Discv5.ShellSockaddr.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

def useV4 (s : State) : Prop := family s = 4#64 ∧ tag s = 4#64
instance (s : State) : Decidable (useV4 s) := inferInstanceAs (Decidable (_ ∧ _))

def nativeTrace (s : State) : List Observation :=
  if useV4 s then v4Trace s else if family s = 6#64 then v6Trace s else rejectedTrace s

def nativeMemory (s : State) : Memory :=
  if useV4 s then v4Memory s else if family s = 6#64 then v6Memory s else (cleared s).mem

def nativeStatus (s : State) : Address :=
  if useV4 s then 16#64 else if family s = 6#64 then 28#64 else 0#64

structure Facts (s t : State) (trace : List Observation) : Prop where
  completed : Completed .linux s.pc (continuation s) s trace t
  traceEq : trace = nativeTrace s
  frame : MemoryFrame s t
  written : t.mem = nativeMemory s
  status : t.readReg64 .x0 = nativeStatus s
  abi : Preserved s t
  effects : EnvironmentalFrame s t

theorem execute {s : State} (entry : Entry .linux s) : ∃ t trace, Facts s t trace := by
  by_cases four : useV4 s
  · obtain ⟨t, path, frame, mem, status, abi, effects⟩ := ipv4 entry four.1 four.2
    refine ⟨t, v4Trace s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
    · simp [nativeTrace, four]
    · simpa [nativeMemory, four] using mem
    · simpa [nativeStatus, four] using status
  · by_cases six : family s = 6#64
    · obtain ⟨t, path, frame, mem, status, abi, effects⟩ := ipv6 entry six
      refine ⟨t, v6Trace s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
      · simp [nativeTrace, four, six]
      · simpa [nativeMemory, four, six] using mem
      · simpa [nativeStatus, four, six] using status
    · obtain ⟨t, path, frame, mem, status, abi, effects⟩ := rejected entry six
        (fun h k => four ⟨h, k⟩)
      refine ⟨t, rejectedTrace s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
      · simp [nativeTrace, four, six]
      · simpa [nativeMemory, four, six] using mem
      · simpa [nativeStatus, four, six] using status

theorem complete {s t : State} {trace : List Observation} (entry : Entry .linux s)
    (done : Completed .linux s.pc (continuation s) s trace t) : Facts s t trace := by
  obtain ⟨u, events, facts⟩ := execute entry
  obtain ⟨rfl, rfl⟩ := facts.completed.unique done
  exact facts

private theorem family4_iff (s : State) :
    (UInt64.ofNat (family s).toNat == 4) = true ↔ family s = 4#64 := by
  change (UInt64.ofNat (family s).toNat == 4) = true ↔ _
  rw [beq_iff_eq]
  constructor
  · intro h
    have eq := congrArg UInt64.toBitVec h
    change BitVec.ofNat 64 (family s).toNat = 4#64 at eq
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq
  · intro h
    rw [h]
    rfl

private theorem family6_iff (s : State) :
    (UInt64.ofNat (family s).toNat == 6) = true ↔ family s = 6#64 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have eq := congrArg UInt64.toBitVec h
    change BitVec.ofNat 64 (family s).toNat = 6#64 at eq
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq
  · intro h
    rw [h]
    rfl

theorem reference {s t : State} {trace : List Observation} {e : UDPEndpoint}
    (facts : Facts s t trace) (layout : Encoded s e) : Result .linux s t e := by
  cases e with
  | ipv4 e port =>
    have tag4 : tag s = 4#64 := layout.2.1
    by_cases four : family s = 4#64
    · have choice : useV4 s := ⟨four, tag4⟩
      simp only [Result, sockaddr]
      rw [if_pos ((family4_iff s).mpr four)]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, encoded, ProfileABI] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_pos choice]
        exact ipv4_bytes s e port layout i bound
    · have choice : ¬ useV4 s := fun h => four h.1
      by_cases six : family s = 6#64
      · simp only [Result, sockaddr]
        rw [if_neg (fun h => four ((family4_iff s).mp h)), if_pos ((family6_iff s).mpr six)]
        refine ⟨?_, ?_⟩
        · simpa [nativeStatus, choice, six, encoded, ProfileABI] using facts.status
        · intro i bound
          rw [facts.written, nativeMemory, if_neg choice, if_pos six]
          exact mapped_bytes s e port layout i bound
      · simp only [Result, sockaddr]
        rw [if_neg (fun h => four ((family4_iff s).mp h)), if_neg (fun h => six ((family6_iff s).mp h))]
        refine ⟨?_, ?_⟩
        · simpa [nativeStatus, choice, six] using facts.status
        · intro i bound
          rw [facts.written, nativeMemory, if_neg choice, if_neg six]
          exact zeroed s i bound
  | ipv6 e port =>
    have tag6 : tag s = 6#64 := layout.2.1
    have choice : ¬ useV4 s := by
      intro h
      have clash := h.2
      rw [tag6] at clash
      contradiction
    by_cases six : family s = 6#64
    · simp only [Result, sockaddr]
      rw [if_pos ((family6_iff s).mpr six)]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, six, encoded, ProfileABI] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_neg choice, if_pos six]
        exact ipv6_bytes s e port layout i bound
    · simp only [Result, sockaddr]
      rw [if_neg (fun h => six ((family6_iff s).mp h))]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, six] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_neg choice, if_neg six]
        exact zeroed s i bound

theorem trace_public {s u : State} (pub : SamePublic s u) : nativeTrace s = nativeTrace u := by
  obtain ⟨pc, src, dst, fam, tagged, _⟩ := pub
  simp only [nativeTrace, useV4, v4Trace, v6Trace, rejectedTrace, prepareTrace,
    plain, reading, writing, sitePC, pc, src, dst, fam, tagged]

theorem status_public {s u : State} (pub : SamePublic s u) : nativeStatus s = nativeStatus u := by
  obtain ⟨_, _, _, fam, tagged, _⟩ := pub
  simp only [nativeStatus, useV4, fam, tagged]

theorem trace_bound (s : State) : (nativeTrace s).length ≤ 24 := by
  unfold nativeTrace
  split
  · change 16 ≤ 24
    decide
  · split
    · unfold v6Trace
      split
      · change 18 ≤ 24
        decide
      · change 22 ≤ 24
        decide
    · unfold rejectedTrace
      split <;> change 11 ≤ 24 <;> decide

end Discv5.ShellSockaddr.ARM64.Linux
