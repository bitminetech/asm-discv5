import Proofs.Discv5ShellSockaddrX86_64Bytes
import Proofs.Discv5ShellSockaddrX86_64IPv6
import Proofs.Discv5ShellSockaddrX86_64Reject

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

def useV4 (s : Cpu) : Prop := family s = 4#64 ∧ tag s = 4#64
instance (s : Cpu) : Decidable (useV4 s) := inferInstanceAs (Decidable (_ ∧ _))

def nativeTrace (profile : Profile) (s : Cpu) : List Access :=
  if useV4 s then v4Trace profile s else if family s = 6#64 then v6Trace profile s else rejectTrace profile s

def nativeMemory (profile : Profile) (s : Cpu) : Mem :=
  if useV4 s then v4Memory profile s else if family s = 6#64 then v6Memory profile s else clearedMemory s

def nativeStatus (s : Cpu) : Address :=
  if useV4 s then 16#64 else if family s = 6#64 then 28#64 else 0#64

structure Facts (profile : Profile) (s t : Cpu) (trace : List Access) : Prop where
  completed : Completed profile s.rip (continuation s) s trace t
  traceEq : trace = nativeTrace profile s
  frame : Frame s t.mem
  written : t.mem = nativeMemory profile s
  status : t.regs.rax = nativeStatus s
  abi : Preserved s t
  effects : Effects s t

theorem execute {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s) :
    ∃ t trace, Facts profile s t trace := by
  by_cases four : useV4 s
  · obtain ⟨t, path, frame, mem, status, abi, effects⟩ := (ipv4 entry four.1 four.2).proved
    refine ⟨t, v4Trace profile s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
    · simp [nativeTrace, four]
    · simpa [nativeMemory, four] using mem
    · simpa [nativeStatus, four] using status
  · by_cases six : family s = 6#64
    · obtain ⟨t, path, frame, mem, status, abi, effects⟩ := (ipv6 entry six).proved
      refine ⟨t, v6Trace profile s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
      · simp [nativeTrace, four, six]
      · simpa [nativeMemory, four, six] using mem
      · simpa [nativeStatus, four, six] using status
    · obtain ⟨t, path, frame, mem, status, abi, effects⟩ :=
        (rejected entry six (fun h k => four ⟨h, k⟩)).proved
      refine ⟨t, rejectTrace profile s, ⟨path, ?_, frame, ?_, ?_, abi, effects⟩⟩
      · simp [nativeTrace, four, six]
      · simpa [nativeMemory, four, six] using mem
      · simpa [nativeStatus, four, six] using status

theorem complete {profile : Profile} {g : Grants} {s t : Cpu} {trace : List Access} (entry : Entry profile g s)
    (done : Completed profile s.rip (continuation s) s trace t) : Facts profile s t trace := by
  obtain ⟨u, events, facts⟩ := execute entry
  obtain ⟨rfl, rfl⟩ := facts.completed.unique done
  exact facts

private theorem family_eq (s : Cpu) (n : UInt64) :
    (UInt64.ofNat (family s).toNat == n) = true ↔ family s = n.toBitVec := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have eq := congrArg UInt64.toBitVec h
    change BitVec.ofNat 64 (family s).toNat = n.toBitVec at eq
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using eq
  · intro h
    rw [h]
    exact UInt64.ofNat_toNat

theorem reference {profile : Profile} {s t : Cpu} {trace : List Access} {e : UDPEndpoint}
    (facts : Facts profile s t trace) (layout : Encoded s e) : Result profile s t e := by
  have f4 : (UInt64.ofNat (family s).toNat == 4) = true ↔ family s = 4#64 := family_eq s 4
  have f6 : (UInt64.ofNat (family s).toNat == 6) = true ↔ family s = 6#64 := family_eq s 6
  cases e with
  | ipv4 e port =>
    have tag4 : tag s = 4#64 := layout.2.1
    by_cases four : family s = 4#64
    · have choice : useV4 s := ⟨four, tag4⟩
      simp only [Result, sockaddr, if_pos (f4.mpr four)]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, encoded] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_pos choice]
        exact ipv4_bytes profile s e port layout i bound
    · have choice : ¬ useV4 s := fun h => four h.1
      by_cases six : family s = 6#64
      · simp only [Result, sockaddr, if_neg (fun h => four (f4.mp h)), if_pos (f6.mpr six)]
        refine ⟨?_, ?_⟩
        · simpa [nativeStatus, choice, six, encoded] using facts.status
        · intro i bound
          rw [facts.written, nativeMemory, if_neg choice, if_pos six]
          exact mapped_bytes profile s e port layout i bound
      · simp only [Result, sockaddr, if_neg (fun h => four (f4.mp h)), if_neg (fun h => six (f6.mp h))]
        refine ⟨?_, ?_⟩
        · simpa [nativeStatus, choice, six] using facts.status
        · intro i bound
          rw [facts.written, nativeMemory, if_neg choice, if_neg six]
          exact cleared_byte s i bound
  | ipv6 e port =>
    have tag6 : tag s = 6#64 := layout.2.1
    have choice : ¬ useV4 s := by
      intro h
      have clash := h.2
      rw [tag6] at clash
      contradiction
    by_cases six : family s = 6#64
    · simp only [Result, sockaddr, if_pos (f6.mpr six)]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, six, encoded] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_neg choice, if_pos six]
        exact ipv6_bytes profile s e port layout i bound
    · simp only [Result, sockaddr, if_neg (fun h => six (f6.mp h))]
      refine ⟨?_, ?_⟩
      · simpa [nativeStatus, choice, six] using facts.status
      · intro i bound
        rw [facts.written, nativeMemory, if_neg choice, if_neg six]
        exact cleared_byte s i bound

theorem trace_public (profile : Profile) {s u : Cpu} (pub : SamePublic s u) :
    nativeTrace profile s = nativeTrace profile u := by
  obtain ⟨pc, src, dst, fam, tagged, stack, _⟩ := pub
  simp only [nativeTrace, useV4, v4Trace, v6Trace, rejectTrace, prepareTrace, headerTrace,
    plain, reading, writing, returning, sitePC, pc, src, dst, fam, tagged, stack]

theorem status_public {s u : Cpu} (pub : SamePublic s u) : nativeStatus s = nativeStatus u := by
  obtain ⟨_, _, _, fam, tagged, _, _⟩ := pub
  simp only [nativeStatus, useV4, fam, tagged]

theorem trace_bound (profile : Profile) (s : Cpu) : (nativeTrace profile s).length ≤ 26 := by
  unfold nativeTrace
  split
  · cases profile
    · change 18 ≤ 26; decide
    · change 18 ≤ 26; decide
    · change 19 ≤ 26; decide
  · split
    · unfold v6Trace
      split
      · cases profile
        · change 22 ≤ 26; decide
        · change 22 ≤ 26; decide
        · change 23 ≤ 26; decide
      · cases profile
        · change 23 ≤ 26; decide
        · change 23 ≤ 26; decide
        · change 24 ≤ 26; decide
    · unfold rejectTrace
      split <;> change 14 ≤ 26 <;> decide

end Discv5.ShellSockaddr.X86_64
