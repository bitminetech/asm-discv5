import Proofs.Discv5ShellReceiveARM64WindowsEffectHead

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux (patch)
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem clock_cut {base api stop c s out trace}
    (run : Discv5.ShellNow.ARM64.System.Returned .windows base api stop c s trace out) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Discv5.ShellNow.ARM64.System.Segment .windows base api stop c s (trace.take n) mid := by
  induction run generalizing n with
  | done =>
    have zero : n = 0 := by simpa using fits
    subst n
    exact ⟨_, .empty _⟩
  | instruction live inside normal code fetch tail ih =>
    cases n with
    | zero => exact ⟨_, .empty _⟩
    | succ n =>
      obtain ⟨mid, child⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, .instruction live inside normal code fetch child⟩
  | boundary live inside binding args link tail ih =>
    cases n with
    | zero => exact ⟨_, .empty _⟩
    | succ n =>
      obtain ⟨mid, child⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, .boundary live inside binding args link child⟩

private theorem endpoint_cut {base stop s out trace}
    (run : Discv5.ShellEndpoint.ARM64.Completed .windows base stop s trace out) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Discv5.ShellEndpoint.ARM64.Segment .windows base stop s (trace.take n) mid := by
  induction run generalizing n with
  | returned =>
    have zero : n = 0 := by simpa using fits
    subst n
    exact ⟨_, .nil _⟩
  | next live inside fetched tail ih =>
    cases n with
    | zero => exact ⟨_, .nil _⟩
    | succ n =>
      obtain ⟨mid, child⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, .next live inside fetched child⟩

/-- Instruction-granular prefixes may end at a wrapper boundary or inside
one of the two machine-checked child routines. Native API replies are atomic
at the portable-state boundary. -/
inductive Prefix (api : APIs) (owner : State) (socket : Socket)
    (s : State) (old : Option UInt32) : List Trace → State → Prop
  | caller {front used out pending}
      (run : Replay api owner socket s old front used out pending) :
      Prefix api owner socket s old front out
  | clock {front used child pending internal mid} (c : Completion)
      (wrapper : Replay api owner socket s old front used child pending)
      (target : child.pc = clockPC owner.pc)
      (childRun : Discv5.ShellNow.ARM64.System.Segment .windows child.pc api.clock (resume child) c child internal mid) :
      Prefix api owner socket s old (front ++ internal.map Trace.clock) mid
  | endpoint {front used child pending internal mid}
      (wrapper : Replay api owner socket s old front used child pending)
      (target : child.pc = endpointPC owner.pc)
      (childRun : Discv5.ShellEndpoint.ARM64.Segment .windows child.pc (resume child) child internal mid) :
      Prefix api owner socket s old (front ++ internal.map Trace.endpoint) mid

private theorem Prefix.prepend {api owner socket s t mid old pending front trace used}
    (before : Replay api owner socket s old front used t pending)
    (within : Prefix api owner socket t pending trace mid) :
    Prefix api owner socket s old (front ++ trace) mid := by
  cases within with
  | caller run => exact .caller (before.append run)
  | clock c wrapper target childRun =>
    simpa only [List.append_assoc] using Prefix.clock c (before.append wrapper) target childRun
  | endpoint wrapper target childRun =>
    simpa only [List.append_assoc] using Prefix.endpoint (before.append wrapper) target childRun

theorem Replay.cutInstructions {api owner socket s out old final trace effects}
    (run : Replay api owner socket s old trace effects out final) (n : Nat)
    (fits : n ≤ trace.length) : ∃ mid, Prefix api owner socket s old (trace.take n) mid := by
  induction run generalizing n with
  | done =>
    have zero : n = 0 := by simpa using fits
    subst n
    exact ⟨_, .caller (.done _ _)⟩
  | instruction instr live inside pc fetch decoded loan tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.instruction instr live inside pc fetch decoded loan (.done _ _))⟩
  | @clock s next out old final suffix childTrace effects c pc link frame checked child tail ih =>
    by_cases inner : n ≤ childTrace.length
    · obtain ⟨mid, within⟩ := clock_cut child n inner
      refine ⟨mid, ?_⟩
      rw [List.take_append_of_le_length (by simpa using inner), ← List.map_take]
      simpa using Prefix.clock c (.done s old) pc within
    · have bounds : n - childTrace.length ≤ suffix.length := by
        simp only [List.length_append, List.length_map] at fits
        omega
      obtain ⟨mid, prefixRun⟩ := ih (n-childTrace.length) bounds
      refine ⟨mid, ?_⟩
      rw [List.take_append, List.length_map]
      rw [List.take_of_length_le (by simp; omega)]
      simpa using prefixRun.prepend (.clock c pc link frame checked child (.done next old))
  | @endpoint s next out old final suffix childTrace effects pc link checked source dest child tail ih =>
    by_cases inner : n ≤ childTrace.length
    · obtain ⟨mid, within⟩ := endpoint_cut child n inner
      refine ⟨mid, ?_⟩
      rw [List.take_append_of_le_length (by simpa using inner), ← List.map_take]
      simpa using Prefix.endpoint (.done s old) pc within
    · have bounds : n - childTrace.length ≤ suffix.length := by
        simp only [List.length_append, List.length_map] at fits
        omega
      obtain ⟨mid, prefixRun⟩ := ih (n-childTrace.length) bounds
      refine ⟨mid, ?_⟩
      rw [List.take_append, List.length_map]
      rw [List.take_of_length_le (by simp; omega)]
      simpa using prefixRun.prepend (.endpoint pc link checked source dest child (.done next old))
  | poll regs c live pc link frame args loan tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.poll regs c live pc link frame args loan (.done _ _))⟩
  | receive regs c live pc link frame args loan sender tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.receive regs c live pc link frame args loan sender (.done _ _))⟩
  | lastError regs e valid live pc link frame tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.lastError regs e valid live pc link frame (.done _ _))⟩

theorem Replay.prefixWithin {api table deadline owner socket s out old final trace effects}
    (_entry : Entry api table socket deadline owner)
    (run : Replay api owner socket s old trace effects out final) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Prefix api owner socket s old (trace.take n) mid ∧
      TraceWithin api owner (trace.take n) := by
  obtain ⟨mid, actual⟩ := run.cutInstructions n fits
  exact ⟨mid, actual, fun access present =>
    run.traceWithin access (List.mem_of_mem_take present)⟩

theorem Replay.commutePrefixes {api table deadline owner socket s out old final trace effects a}
    (entry : Entry api table socket deadline owner)
    (independent : Peer api owner a) (byte : BitVec 8)
    (run : Replay api owner socket s old trace effects out final)
    (n : Nat) (fits : n ≤ trace.length) :
    ∃ mid other,
      Prefix api owner socket s old (trace.take n) mid ∧
      Prefix api (patch owner a byte) socket (patch s a byte) old (trace.take n) other ∧
      TraceWithin api owner (trace.take n) ∧
      TraceWithin api (patch owner a byte) (trace.take n) ∧
      Replay api (patch owner a byte) socket (patch s a byte) old trace effects
        (patch out a byte) final := by
  obtain ⟨mid, left, within⟩ := run.prefixWithin entry n fits
  have patched := run.commute entry independent byte
  obtain ⟨other, right, withinPatched⟩ :=
    patched.prefixWithin (entry.peer independent byte) n fits
  exact ⟨mid, other, left, right, within, withinPatched, patched⟩

end Discv5.ShellReceive.ARM64.Windows
