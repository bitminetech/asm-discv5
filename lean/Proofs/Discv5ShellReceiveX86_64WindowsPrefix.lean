import Proofs.Discv5ShellReceiveX86_64WindowsEffectHead

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Completion Grants)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem clock_cut {api stop c s out trace}
    (run : Discv5.ShellNow.X86_64.Windows.Replay api stop c s trace out) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Discv5.ShellNow.X86_64.Windows.Replay api stop c s (trace.take n) mid := by
  induction run generalizing n with
  | done =>
    have zero : n = 0 := by simpa using fits
    subst n
    exact ⟨_, .done _⟩
  | instruction instr live inside normal fetch took tail ih =>
    cases n with
    | zero => exact ⟨_, .done _⟩
    | succ n =>
      obtain ⟨mid, child⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, .instruction instr live inside normal fetch took child⟩
  | clock live binding inside args tail ih =>
    cases n with
    | zero => exact ⟨_, .done _⟩
    | succ n =>
      obtain ⟨mid, child⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, .clock live binding inside args child⟩

private theorem endpoint_cut {base stop s out trace}
    (run : Discv5.ShellEndpoint.X86_64.Completed .windows base stop s trace out) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Discv5.ShellEndpoint.X86_64.Segment .windows base stop s (trace.take n) mid := by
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
inductive Prefix (g : Grants) (api : APIs) (owner : Cpu) (socket : Socket)
    (s : Cpu) (old : Option UInt32) : List Trace → Cpu → Prop
  | caller {front used out pending}
      (run : Replay g api owner socket s old front used out pending) :
      Prefix g api owner socket s old front out
  | clock {front used child pending internal mid} (c : Completion)
      (wrapper : Replay g api owner socket s old front used child pending)
      (target : child.rip = clockPC owner.rip)
      (childRun : Discv5.ShellNow.X86_64.Windows.Replay api.clock (resume child) c child internal mid) :
      Prefix g api owner socket s old (front ++ internal.map Trace.clock) mid
  | endpoint {front used child pending internal mid}
      (wrapper : Replay g api owner socket s old front used child pending)
      (target : child.rip = endpointPC owner.rip)
      (childRun : Discv5.ShellEndpoint.X86_64.Segment .windows child.rip (resume child) child internal mid) :
      Prefix g api owner socket s old (front ++ internal.map Trace.endpoint) mid

private theorem Prefix.prepend {g api owner socket s t mid old pending front trace used}
    (before : Replay g api owner socket s old front used t pending)
    (within : Prefix g api owner socket t pending trace mid) :
    Prefix g api owner socket s old (front ++ trace) mid := by
  cases within with
  | caller run => exact .caller (before.append run)
  | clock c wrapper target childRun =>
    simpa only [List.append_assoc] using Prefix.clock c (before.append wrapper) target childRun
  | endpoint wrapper target childRun =>
    simpa only [List.append_assoc] using Prefix.endpoint (before.append wrapper) target childRun

theorem Replay.cutInstructions {g api owner socket s out old final trace effects}
    (run : Replay g api owner socket s old trace effects out final) (n : Nat)
    (fits : n ≤ trace.length) : ∃ mid, Prefix g api owner socket s old (trace.take n) mid := by
  induction run generalizing n with
  | done =>
    have zero : n = 0 := by simpa using fits
    subst n
    exact ⟨_, .caller (.done _ _)⟩
  | instruction site instr live inside pc fetch decoded loan tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.instruction site instr live inside pc fetch decoded loan (.done _ _))⟩
  | @clock s next out old final suffix childTrace effects c pc link frame checked child tail ih =>
    by_cases inner : n ≤ childTrace.length
    · obtain ⟨mid, within⟩ := clock_cut child.1 n inner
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
  | @endpoint s next out old final suffix childTrace effects pc link frame checked source dest child tail ih =>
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
      simpa using prefixRun.prepend (.endpoint pc link frame checked source dest child (.done next old))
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
  | lastError regs e valid live pc link frame loan tail ih =>
    cases n with
    | zero => exact ⟨_, .caller (.done _ _)⟩
    | succ n =>
      obtain ⟨mid, prefixRun⟩ := ih n (by simp only [List.length_cons] at fits; omega)
      exact ⟨mid, prefixRun.prepend (.lastError regs e valid live pc link frame loan (.done _ _))⟩

theorem Replay.prefixWithin {g api table deadline owner socket s out old final trace effects}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket s old trace effects out final) (n : Nat)
    (fits : n ≤ trace.length) :
    ∃ mid, Prefix g api owner socket s old (trace.take n) mid ∧
      TraceWithin g api owner (trace.take n) := by
  obtain ⟨mid, actual⟩ := run.cutInstructions n fits
  exact ⟨mid, actual, fun access present =>
    run.traceWithin entry access (List.mem_of_mem_take present)⟩

theorem Replay.commutePrefixes {g api table deadline owner socket s out old final trace effects a}
    (entry : Entry g api table socket deadline owner)
    (independent : Peer api owner a) (byte : BitVec 8)
    (run : Replay g api owner socket s old trace effects out final)
    (n : Nat) (fits : n ≤ trace.length) :
    ∃ mid other,
      Prefix g api owner socket s old (trace.take n) mid ∧
      Prefix g api (patch owner a byte) socket (patch s a byte) old (trace.take n) other ∧
      TraceWithin g api owner (trace.take n) ∧
      TraceWithin g api (patch owner a byte) (trace.take n) ∧
      Replay g api (patch owner a byte) socket (patch s a byte) old trace effects
        (patch out a byte) final := by
  obtain ⟨mid, left, within⟩ := run.prefixWithin entry n fits
  have patched := run.commute entry independent byte
  obtain ⟨other, right, withinPatched⟩ :=
    patched.prefixWithin (entry.peer independent byte) n fits
  exact ⟨mid, other, left, right, within, withinPatched, patched⟩

end Discv5.ShellReceive.X86_64.Windows
