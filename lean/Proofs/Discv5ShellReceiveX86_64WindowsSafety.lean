import Proofs.Discv5ShellReceiveX86_64WindowsAmbient
import Proofs.Discv5ShellReceiveX86_64WindowsPending
import Equal.Discv5ShellNowX86_64Windows
import Equal.Discv5ShellEndpointX86_64Windows

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Granted Completion)
open Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.X86_64 (offset_in)

def HomeOffsets (offsets : List Nat) : Prop := ∀ off ∈ offsets, off < 32

def TraceGrant (g : Grants) (api : APIs) (owner : Cpu) : Trace → Prop
  | .nativeInstruction access =>
      ∃ (before : Cpu) (instr : Instr) (site : Site), access = observe before instr ∧ before.rip = site.pc owner.rip ∧
        decode site.encoding = some instr ∧ AccessLoan g owner before instr ∧
        ∀ i < site.encoding.length,
          let a := before.rip + BitVec.ofNat 64 i
          g.executable a ∧ canonical a = true
  | .clock access =>
      ∃ child, child.rip = clockPC owner.rip ∧ child.regs.rsp = localBase owner - 8 ∧
        Granted g api.clock child access
  | .endpoint access =>
      ∃ child, child.rip = endpointPC owner.rip ∧ child.regs.rsp = localBase owner - 8 ∧
        Reads g owner child.regs.rdi 24 ∧ Writes g owner child.regs.rsi 32 ∧
        Discv5.ShellEndpoint.X86_64.EventGranted .windows ⟨g.executable, g.readable, g.writable⟩ child access
  | .poll pc args home =>
      pc = api.poll ∧ HomeOffsets home ∧
        ∃ before, before.rip = pc ∧ before.regs.rsp = localBase owner - 8 ∧
          pollCall before = args ∧ pollLoan g owner before
  | .receive pc args payload sender home =>
      pc = api.receive ∧ (∀ off ∈ payload, off < packetCapacity) ∧
        (∀ off ∈ sender, off < senderCapacity) ∧ HomeOffsets home ∧
        ∃ before, before.rip = pc ∧ before.regs.rsp = localBase owner - 8 ∧
          receiveCall before = args ∧ receiveLoan g owner before
  | .lastError pc home =>
      pc = api.error ∧ HomeOffsets home ∧
        ∃ before, before.rip = pc ∧ before.regs.rsp = localBase owner - 8 ∧ homeLoan g owner before

def TraceWithin (g : Grants) (api : APIs) (owner : Cpu) (trace : List Trace) : Prop :=
  ∀ access ∈ trace, TraceGrant g api owner access

private theorem site_granted {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (site : Site)
    (i : Nat) (within : i < site.encoding.length) :
    let a := site.pc owner.rip + BitVec.ofNat 64 i
    g.executable a ∧ canonical a = true := by
  have grants (r : Region) (member : r ∈ linkedCode owner) (j : Nat) (inside : j < r.size) :
      g.executable (r.base + BitVec.ofNat 64 j) ∧ canonical (r.base + BitVec.ofNat 64 j) = true :=
    entry.execute r member _ (offset_in (entry.regionsValid r (by simp [member])) inside)
  cases site with
  | wrapper slot =>
      obtain ⟨_, fits, _⟩ := wrapperShape slot
      change i < chunks[slot.val]!.length at within
      change g.executable (owner.rip + BitVec.ofNat 64 offsets[slot.val]! + BitVec.ofNat 64 i) ∧
        canonical (owner.rip + BitVec.ofNat 64 offsets[slot.val]! + BitVec.ofNat 64 i) = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact grants ⟨owner.rip, body.length⟩ (by simp [linkedCode, codeRegions]) _ (by change offsets[slot.val]! + i < body.length; omega)
  | pollThunk =>
      exact grants ⟨pollPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) _ within
  | receiveThunk =>
      exact grants ⟨receivePC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) _ within
  | errorThunk =>
      exact grants ⟨errorPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) _ within

private theorem home_offsets (c : Discv5.ShellNow.X86_64.Windows.Completion) :
    HomeOffsets (homeOffsets c) := by
  intro off found
  obtain ⟨pair, _, rfl⟩ := List.mem_map.mp found
  exact pair.1.isLt

theorem Replay.traceWithin {g api table deadline owner socket s out old final trace effects}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket s old trace effects out final) : TraceWithin g api owner trace := by
  induction run with
  | done => simp [TraceWithin]
  | instruction site instr _ _ pc _ decoded loan _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, instr, site, rfl, pc, decoded, loan, fun i fits => pc ▸ site_granted entry site i fits⟩
      · exact ih _ later
  | clock c pc _ frame childEntry child _ ih =>
      have safe := (X86_64.Windows.discv5_shell_now.equal.memorySafety _ _ c _ _ _ childEntry child).1
      intro access member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp first
        exact ⟨_, pc, frame, safe actual found⟩
      · exact ih _ later
  | endpoint pc _ frame childEntry source target child _ ih =>
      have safe := (X86_64.Windows.discv5_shell_endpoint.equal.memorySafety _ _ _ _ childEntry child).1
      intro access member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp first
        exact ⟨_, pc, frame, source, target, safe actual found⟩
      · exact ih _ later
  | poll regs _ _ pc _ frame _ loan _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨pc, home_offsets regs, _, rfl, frame, rfl, loan⟩
      · exact ih _ later
  | receive regs completion _ pc _ frame _ loan _ _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨pc, ?_, ?_, home_offsets regs, _, rfl, frame, rfl, loan⟩
        · intro off found
          obtain ⟨pair, present, rfl⟩ := List.mem_map.mp found
          exact completion.payload_offsets pair present
        · intro off found
          obtain ⟨pair, _, rfl⟩ := List.mem_map.mp found
          exact pair.1.isLt
      · exact ih _ later
  | lastError regs _ _ _ pc _ frame loan _ ih =>
      intro access member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨pc, home_offsets regs, _, rfl, frame, loan⟩
      · exact ih _ later

theorem Refines.memory_safety {g api table owner socket deadline result effects out trace actual final}
    (entry : Entry g api table socket deadline owner)
    (spec : Refines g api owner socket deadline result effects)
    (run : Replay g api owner socket owner none trace actual out final)
    (atReturn : out.rip = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    TraceWithin g api owner trace ∧ Frame owner out ∧ final = none := by
  obtain ⟨_, _, _, returned, _, last, _, _, _⟩ := spec.finished entry run atReturn inputs
  exact ⟨run.traceWithin entry, returned.frame, last⟩

theorem Refines.prefix_safe {g api table owner socket deadline result effects mid pre used remaining pending}
    (entry : Entry g api table socket deadline owner)
    (spec : Refines g api owner socket deadline result effects)
    (run : Replay g api owner socket owner none pre used mid pending)
    (inputs : effects.map Effect.input = used.map Effect.input ++ remaining) :
    TraceWithin g api owner pre ∧ pre.length ≤ 120 ∧ used.length ≤ 4 :=
  ⟨run.traceWithin entry, spec.prefix_bound entry run inputs⟩

theorem pending_poll_safe {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first : Completion) :
    ∃ pending trace,
      Replay g api owner socket owner none trace [.clock first] pending none ∧
      trace.length ≤ 42 ∧ TraceWithin g api owner trace ∧
      PendingPoll g api owner pending socket (firstInterval deadline first) := by
  obtain ⟨pending, trace, run, bound, waits⟩ := pending_poll entry first
  exact ⟨pending, trace, run, bound, run.traceWithin entry, waits⟩

end Discv5.ShellReceive.X86_64.Windows
