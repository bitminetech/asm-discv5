import Proofs.Discv5ShellReceiveARM64WindowsAmbient
import Proofs.Discv5ShellReceiveARM64WindowsPending
import Equal.Discv5ShellNowARM64Windows
import Equal.Discv5ShellEndpointARM64Windows

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellNow.ARM64.System (Granted Completion)
open Discv5.ShellReceive.WindowsBoundary

/-- A footprint witness records the physical access at the corresponding
instant. Child observations carry the checked callee's own grants, with
its PC, stack and arguments tied to the caller's loans. -/
def TraceGrant (api : APIs) (owner : State) : Trace → Prop
  | .nativeInstruction access =>
      ∃ before instr, access = observe instr before ∧
        ImageInstruction owner.pc before.pc instr ∧ before.mem.canExec before.pc 4 = true ∧
        AccessLoan owner before instr
  | .clock access =>
      ∃ child, child.pc = clockPC owner.pc ∧ child.sp = localBase owner ∧
        Granted .windows api.clock child access
  | .endpoint access =>
      ∃ child, child.pc = endpointPC owner.pc ∧ Reads owner child (child.readReg64 .x0) 24 ∧
        Writes owner child (child.readReg64 .x1) 32 ∧ Discv5.ShellEndpoint.ARM64.Granted child access
  | .poll pc args =>
      pc = api.poll ∧ ∃ before, before.pc = pc ∧ pollCall before = args ∧ pollLoan owner before
  | .receive pc args payload sender =>
      pc = api.receive ∧ (∀ off ∈ payload, off < packetCapacity) ∧
        (∀ off ∈ sender, off < senderCapacity) ∧
        ∃ before, before.pc = pc ∧ receiveCall before = args ∧ receiveLoan owner before
  | .lastError pc => pc = api.error

def TraceWithin (api : APIs) (owner : State) (trace : List Trace) : Prop :=
  ∀ access ∈ trace, TraceGrant api owner access

private theorem fetch_exec {base : Address} {s : State} {instr : Instr}
    (fetched : (program base).fetchMem s.mem s.pc = some instr) :
    s.mem.canExec s.pc 4 = true := by
  by_cases can : s.mem.canExec s.pc 4 = true
  · exact can
  · have noExternal : (program base).externAt? s.pc = none := rfl
    simp only [Program.fetchMem, noExternal, Option.isSome_none, Bool.false_eq_true, ite_false] at fetched
    have no : s.mem.canExec s.pc 4 = false := Bool.eq_false_iff.mpr can
    simp [no] at fetched

theorem Replay.traceWithin {api owner socket s out old final trace effects}
    (run : Replay api owner socket s old trace effects out final) : TraceWithin api owner trace := by
  induction run with
  | done => simp [TraceWithin]
  | instruction instr _ _ _ fetched encoded loan _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, instr, rfl, encoded, fetch_exec fetched, loan⟩
      · exact ih _ later
  | clock c pc _ frame entry child _ ih =>
      have safe := (ARM64.Windows.discv5_shell_now.equal.memorySafety _ c _ _ _ entry child).1
      intro access member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp first
        exact ⟨_, pc, frame, safe actual found⟩
      · exact ih _ later
  | endpoint pc _ entry source target child _ ih =>
      have safe := (ARM64.Windows.discv5_shell_endpoint.equal.memorySafety _ _ _ entry child).1
      intro access member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp first
        exact ⟨_, pc, source, target, safe actual found⟩
      · exact ih _ later
  | poll _ _ _ pc _ _ _ loan _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨pc, _, rfl, rfl, loan⟩
      · exact ih _ later
  | receive _ completion _ pc _ _ _ loan _ _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨pc, ?_, ?_, _, rfl, rfl, loan⟩
        · intro off found
          obtain ⟨pair, present, rfl⟩ := List.mem_map.mp found
          exact completion.payload_offsets pair present
        · intro off found
          obtain ⟨pair, _, rfl⟩ := List.mem_map.mp found
          exact pair.1.isLt
      · exact ih _ later
  | lastError _ _ _ _ pc _ _ _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact pc
      · exact ih _ later

theorem Refines.memory_safety {api table owner socket deadline result effects out trace actual final}
    (entry : Entry api table socket deadline owner)
    (spec : Refines api owner socket deadline result effects)
    (run : Replay api owner socket owner none trace actual out final)
    (atReturn : out.pc = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    TraceWithin api owner trace ∧ Frame owner out ∧ final = none := by
  obtain ⟨_, _, _, returned, _, last, _, _, _⟩ := spec.finished entry run atReturn inputs
  exact ⟨run.traceWithin, returned.frame, last⟩

theorem Refines.prefix_safe {api table owner socket deadline result effects mid pre used remaining pending}
    (entry : Entry api table socket deadline owner)
    (spec : Refines api owner socket deadline result effects)
    (run : Replay api owner socket owner none pre used mid pending)
    (inputs : effects.map Effect.input = used.map Effect.input ++ remaining) :
    TraceWithin api owner pre ∧ pre.length ≤ 146 ∧ used.length ≤ 4 :=
  ⟨run.traceWithin, spec.prefix_bound entry run inputs⟩

theorem pending_poll_safe {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first : Completion) :
    ∃ pending trace,
      Replay api owner socket owner none trace [.clock first] pending none ∧
      trace.length ≤ 50 ∧ TraceWithin api owner trace ∧
      PendingPoll api owner pending socket (firstInterval deadline first) := by
  obtain ⟨pending, trace, run, bound, waits⟩ := pending_poll entry first
  exact ⟨pending, trace, run, bound, run.traceWithin, waits⟩

end Discv5.ShellReceive.ARM64.Windows
