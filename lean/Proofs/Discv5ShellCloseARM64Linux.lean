import Proofs.Discv5ShellCloseARM64LinuxConcurrent

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ShellSockaddr.ARM64 (Span Within slice)
open Discv5.Bucket.ARM64 (read64_write64)

private theorem complete {c : Completion} {owned : Option Socket} {table : DescriptorTable}
    {s t : State} {events : List Observation} (entry : Entry owned table s)
    (done : Returned s.pc (continuation s) c s events t) :
    t = terminal c s ∧ events = trace s :=
  done.unique (execute c entry)

private theorem found_owned {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) : found s = slot owned := entry.descriptor

private theorem open_word {socket : Socket} {table : DescriptorTable} (valid : Owns table (some socket)) :
    socket.fd ≠ closed := by
  intro eq
  have width := valid.1
  rw [eq] at width
  exact (show ¬ closed.toNat < 2^31 by decide) width

private theorem table_trace {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) :
    (trace s).filterMap Observation.call = (owned.toList.map fun socket => ⟨57, socket.fd⟩) := by
  cases owned with
  | none => simp [trace, found_owned entry, slot, quiet, readSocket]
  | some socket =>
    simp [trace, found_owned entry, slot, open_word entry.owns, quiet, readSocket, markSocket, syscall]

private theorem table_match {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) :
    nativeTable table (trace s) = (reference table (next owned)).table := by
  unfold nativeTable
  rw [table_trace entry]
  cases owned with
  | none => rfl
  | some socket => simp [reference, next]; rfl

private theorem terminal_slot (c : Completion) (s : State) :
    (terminal c s).mem.read64 (context s) = closed := by
  by_cases test : found s = closed
  · simpa only [terminal, zeroed, arrival, if_pos test] using test
  · rw [terminal, zeroed, arrival, if_neg test]
    exact read64_write64 _ _ _

private theorem terminal_status (c : Completion) (s : State) : (terminal c s).readReg64 .x0 = 0 := rfl

private theorem terminal_frame (c : Completion) (s : State) :
    Frame (context s) s.mem (terminal c s).mem := by
  by_cases test : found s = closed
  · rw [terminal, zeroed, arrival, if_pos test]
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  · rw [terminal, zeroed, arrival, if_neg test]
    exact frame_write _ _ _

set_option linter.unusedSimpArgs false in
private theorem saved_reg (s : State) (w r : BitVec 5) (v : Address) (different : r ≠ w) :
    (s.writeReg64 (.gpr w) v).regs.read r = s.regs.read r := by
  by_cases ignored : (w == 31#5) = true <;>
    simp only [State.writeReg64, ignored, Bool.false_eq_true, if_true, if_false, RegFile.read, RegFile.write, different]

private theorem keep_pc (s : State) (pc : Address) (r : BitVec 5) :
    (s.setPC pc).regs.read r = s.regs.read r := rfl
private theorem keep_flags (s : State) (flags : PState) (r : BitVec 5) :
    (s.setPState flags).regs.read r = s.regs.read r := rfl
private theorem keep_memory (s : State) (m : Memory) (r : BitVec 5) :
    (s.setMem m).regs.read r = s.regs.read r := rfl

private theorem terminal_abi (c : Completion) {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) : ABI s (terminal c s) := by
  by_cases test : found s = closed
  all_goals
    simp only [terminal, zeroed, arrival, test, if_true, if_false]
    refine ⟨rfl, entry.running, rfl, ?_⟩
    intro r h0 h8 h9 h10
    change r ≠ 0#5 at h0
    simp only [called, prepared, marked, sentinel, branched, checked, loaded, saved, Reg.x0]
    repeat' first
      | rw [keep_pc]
      | rw [keep_memory]
      | rw [keep_flags]
      | rw [saved_reg _ _ _ _ h0]
      | rw [saved_reg _ _ _ _ h8]
      | rw [saved_reg _ _ _ _ h9]
      | rw [saved_reg _ _ _ _ h10]

private theorem terminal_preserved (c : Completion) (s : State) :
    {(terminal c s) with pc := 0, regs := RegFile.empty, pstate := s.pstate, mem := Memory.empty} =
    {s with pc := 0, regs := RegFile.empty, mem := Memory.empty} := by
  by_cases test : found s = closed <;> simp only [terminal, zeroed, arrival, test, if_true, if_false] <;> rfl

private theorem instruction_grant {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) (site : Nat) (bound : site < 10) :
    Span s.pc 40 (sitePC s.pc site) 4 ∧ s.mem.canExec (sitePC s.pc site) 4 = true :=
  ⟨slice (off := 4 * site) (by omega), (entry.imageLoaded ⟨site, bound⟩).2.1⟩

private theorem quiet_grant {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) (site : Nat) (bound : site < 10) :
    Granted s owned table (quiet s site) := by
  obtain ⟨span, exec⟩ := instruction_grant entry site bound
  exact ⟨span, exec, (fun _ _ he => by cases he), (fun _ _ he => by cases he), (fun _ he => by cases he)⟩

private theorem read_grant {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) : Granted s owned table (readSocket s) := by
  obtain ⟨span, exec⟩ := instruction_grant entry 1 (by decide)
  refine ⟨span, exec, ?_, (fun _ _ he => by cases he), (fun _ he => by cases he)⟩
  intro a n equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
  exact ⟨fun i fit => ⟨i, fit, rfl⟩, entry.socketRead⟩

private theorem write_grant {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) : Granted s owned table (markSocket s) := by
  obtain ⟨span, exec⟩ := instruction_grant entry 5 (by decide)
  refine ⟨span, exec, (fun _ _ he => by cases he), ?_, (fun _ he => by cases he)⟩
  intro a n equal
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
  exact ⟨fun i fit => ⟨i, fit, rfl⟩, entry.socketWrite⟩

private theorem call_grant {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) (active : found s ≠ closed) : Granted s owned table (syscall s) := by
  obtain ⟨span, exec⟩ := instruction_grant entry 7 (by decide)
  refine ⟨span, exec, (fun _ _ he => by cases he), (fun _ _ he => by cases he), ?_⟩
  intro call equal
  obtain rfl := (Option.some.inj equal : (⟨57, found s⟩ : Call) = call)
  cases owned with
  | none => exact False.elim (active entry.descriptor)
  | some socket => exact ⟨rfl, socket, rfl, entry.descriptor, entry.owns.2⟩

private theorem grants {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) (event : Observation) (member : event ∈ trace s) :
    Granted s owned table event := by
  by_cases test : found s = closed <;>
    simp only [trace, test, if_true, if_false, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' first | rcases member with member | member
  all_goals
    try subst event
    first
    | exact quiet_grant entry _ (by decide)
    | exact read_grant entry
    | exact write_grant entry
    | exact call_grant entry test

private theorem instruction_member (s : State) (e : Observation) (member : e ∈ trace s) :
    e.instruction ∈ instructions := by
  by_cases test : found s = closed <;>
    simp only [trace, test, if_true, if_false, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' first | rcases member with member | member
  all_goals
    try subst e
    dsimp only [quiet, readSocket, markSocket, syscall]
    decide

private theorem delivered {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry owned table s) (c : Completion) : Delivered owned table c (trace s) := by
  unfold Delivered
  cases owned with
  | none => exact ⟨table_trace entry, rfl, rfl⟩
  | some socket =>
    have detached : nativeTable table (trace s) = release table socket := table_match entry
    refine ⟨table_trace entry, NativeClose.issue _ _ entry.owns, ?_, ?_, rfl, fun _ => rfl⟩
    · rw [detached]
      exact NativeClose.detach _ _ entry.owns
    · rw [detached]
      apply NativeClose.complete
      rw [release_owned]
      simp

private theorem descriptor_prefix {owned : Option Socket} {table : DescriptorTable} {s : State}
    {before after : List Observation} (entry : Entry owned table s) (split : before ++ after = trace s)
    (c : Completion) (fd : Address) (value : Option Nat) :
    PeerDescriptorOrder owned table c before fd value := by
  have events := congrArg (List.filterMap Observation.call) split
  rw [List.filterMap_append, table_trace entry] at events
  cases owned with
  | none =>
    have empty := (List.append_eq_nil_iff.mp events).1
    simp [PeerDescriptorOrder, nativeTable, empty]
  | some socket =>
    unfold PeerDescriptorOrder
    cases head : before.filterMap Observation.call with
    | nil =>
      simp only [List.isEmpty_nil, if_true]
      intro permitted
      exact ⟨detach_keeps_peer table socket fd value permitted entry.owns,
        detach_commutes table socket fd value permitted⟩
    | cons call tail =>
      rw [head] at events
      have only : call = (⟨57, socket.fd⟩ : Call) ∧ tail = [] := by
        have one : call :: (tail ++ List.filterMap Observation.call after) = [⟨57, socket.fd⟩] := events
        exact ⟨(List.cons.inj one).1, (List.append_eq_nil_iff.mp (List.cons.inj one).2).1⟩
      obtain ⟨rfl, rfl⟩ := only
      have detached : nativeTable table before = release table socket := by
        unfold nativeTable
        rw [head]
        simp
        rfl
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, detached]
      exact fun allowed => after_detach_reuse table socket fd value allowed c

private theorem trace_bound (s : State) : (trace s).length ≤ 10 := by
  by_cases test : found s = closed <;> simp [trace, test]

private theorem trace_public {s u : State} (same : SamePublic s u) : trace s = trace u := by
  obtain ⟨pc, atAddr, _, descriptor⟩ := same
  have sameSocket : found s = found u := descriptor
  simp only [trace, quiet, readSocket, markSocket, syscall, pc, atAddr, sameSocket]

theorem prove : Equal requirements where
  reference := by
    intro owned table c s t events entry done
    obtain ⟨rfl,rfl⟩ := complete entry done
    exact ⟨terminal_status c s, terminal_slot c s, table_match entry⟩
  abi := by
    intro owned table c s t events entry done
    rw [(complete entry done).1]
    exact terminal_abi c entry
  memorySafety := by
    intro owned table c s t events entry done
    obtain ⟨rfl,rfl⟩ := complete entry done
    exact ⟨grants entry, (terminal_frame c s).1, (terminal_frame c s).2⟩
  termination := by
    intro owned table c s entry
    have done := execute c entry
    exact ⟨terminal c s, trace s, done, trace_bound s, fun _ _ other => other.unique done⟩
  concurrency := by
    intro owned table c s mid t before after entry first rest
    have split := (complete entry (first.finish rest)).2
    have allowed (event : Observation) (member : event ∈ before ++ after) :
        event.instruction ∈ instructions ∧ Granted s owned table event := by
      rw [split] at member
      exact ⟨instruction_member s event member, grants entry event member⟩
    refine ⟨?_, descriptor_prefix entry split c⟩
    intro a byte peer
    exact ⟨first.commute peer byte (fun e member => allowed e (List.mem_append_left _ member)),
      rest.commute peer byte (fun e member => allowed e (List.mem_append_right _ member))⟩
  publicTrace := by
    intro owned other table peerTable c d s u t v events trace entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same]
  disclosure := by
    intro owned other table peerTable c d s u t v events trace entry peer _ done ran
    rw [(complete entry done).1, (complete peer ran).1, terminal_status, terminal_status]
  timing := by
    intro cost owned other table peerTable c d s u t v events trace entry peer same done ran
    rw [(complete entry done).2, (complete peer ran).2, trace_public same]
  effects := by
    intro owned table c s t events entry done
    obtain ⟨rfl,rfl⟩ := complete entry done
    exact ⟨⟨terminal_preserved c s, table_trace entry, table_match entry⟩, delivered entry c⟩

end Discv5.ShellClose.ARM64.Linux
