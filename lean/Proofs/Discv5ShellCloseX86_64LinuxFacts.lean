import Proofs.Discv5ShellCloseX86_64LinuxRun
import Proofs.Discv5ShellCloseX86_64LinuxDeterminism

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option linter.unusedSimpArgs false

theorem complete {g : Grants} {owned : Option Socket} {table : DescriptorTable}
    {c : CloseCompletion} {s t : Cpu} {events : List Observation}
    (entry : Entry g owned table s) (done : Finished c s t events) :
    t = result c s ∧ events = trace s := by
  have canonicalRun := execute entry c
  exact done.1.unique canonicalRun.1 done.2 canonicalRun.2

private theorem open_word {socket : Socket} {table : DescriptorTable} (valid : Owns table (some socket)) :
    socket.fd ≠ closed := by
  intro eq
  have width := valid.1
  rw [eq] at width
  exact (show ¬ closed.toNat < 2^31 by decide) width

theorem table_trace {owned : Option Socket} {table : DescriptorTable} {g : Grants} {s : Cpu}
    (entry : Entry g owned table s) :
    (trace s).filterMap Observation.call = (owned.toList.map fun socket => ⟨3, socket.fd⟩) := by
  cases owned with
  | none => simp [trace, entry.slotValue, slot, quiet]
  | some socket =>
    simp [trace, entry.slotValue, slot, open_word entry.owns, quiet]

theorem table_match {owned : Option Socket} {table : DescriptorTable} {g : Grants} {s : Cpu}
    (entry : Entry g owned table s) :
    nativeTable table (trace s) = (reference table (next owned)).table := by
  unfold nativeTable
  rw [table_trace entry]
  cases owned with
  | none => rfl
  | some socket => simp [reference, next]; rfl

theorem delivered {owned : Option Socket} {table : DescriptorTable} {g : Grants} {s : Cpu}
    (entry : Entry g owned table s) (c : Completion) : Delivered owned table c (trace s) := by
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

theorem descriptor_prefix {owned : Option Socket} {table : DescriptorTable} {g : Grants} {s : Cpu}
    {before after : List Observation} (entry : Entry g owned table s) (split : before ++ after = trace s)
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
      have only : call = (⟨3, socket.fd⟩ : Call) ∧ tail = [] := by
        have one : call :: (tail ++ List.filterMap Observation.call after) = [⟨3, socket.fd⟩] := events
        exact ⟨(List.cons.inj one).1, (List.append_eq_nil_iff.mp (List.cons.inj one).2).1⟩
      obtain ⟨rfl, rfl⟩ := only
      have detached : nativeTable table before = release table socket := by
        unfold nativeTable
        rw [head]
        simp
        rfl
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, detached]
      exact fun allowed => after_detach_reuse table socket fd value allowed c

theorem trace_bound (s : Cpu) : (trace s).length ≤ 9 := by
  by_cases h : found s = closed <;> simp [trace, h]

theorem trace_public {s t : Cpu} (same : PublicEq s t) : trace s = trace t := by
  obtain ⟨code, stack, ptr, _, slot⟩ := same
  simp [trace, code, stack, ptr, slot]

private theorem event_grant {g : Grants} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g owned table s) (i : Slot)
    (rd wr : Option (Val × Nat)) (call : Option Call)
    (readAllowed : ∀ a n, rd = some (a,n) → ∀ j < n,
      readableRegion s (a + BitVec.ofNat 64 j))
    (writeAllowed : ∀ a n, wr = some (a,n) → ∀ j < n,
      (socketRegion s).Contains (a + BitVec.ofNat 64 j))
    (callAllowed : ∀ v, call = some v → v.number = 3 ∧ ∃ socket,
      owned = some socket ∧ v.descriptor = socket.fd ∧ table socket.fd = some socket.identity) :
    Granted g s owned table ⟨pcAt s.rip i, width i, i, rd, wr, call⟩ := by
  refine ⟨?_, ?_, ?_, callAllowed⟩
  · intro j fits
    have inside := slotByte entry i j fits
    exact ⟨inside, entry.codeGrant _ inside⟩
  · intro a n equal j fits
    have inside := readAllowed a n equal j fits
    exact ⟨inside, entry.readGrant _ inside⟩
  · intro a n equal j fits
    have inside := writeAllowed a n equal j fits
    exact ⟨inside, entry.writeGrant _ inside⟩

theorem all_granted {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (e : Observation) (member : e ∈ trace s) :
    Granted g s owned table e := by
  have callGrant (openSocket : found s ≠ closed) :
      ∃ socket, owned = some socket ∧ found s = socket.fd ∧ table socket.fd = some socket.identity := by
    cases owned with
    | none => exact (openSocket entry.slotValue).elim
    | some socket => exact ⟨socket, rfl, entry.slotValue, entry.owns.2⟩
  have readSlot (a : Val) (n : Nat) (eq : some (s.regs.rdi, 8) = some (a,n)) (j : Nat) (fits : j < n) :
      readableRegion s (a + BitVec.ofNat 64 j) := by
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl (region_offset _ entry.slotValid j fits)
  have readReturn (a : Val) (n : Nat) (eq : some (s.regs.rsp, 8) = some (a,n)) (j : Nat) (fits : j < n) :
      readableRegion s (a + BitVec.ofNat 64 j) := by
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inr (region_offset _ entry.returnSlotValid j fits)
  have writeSlot (a : Val) (n : Nat) (eq : some (s.regs.rdi, 8) = some (a,n)) (j : Nat) (fits : j < n) :
      (socketRegion s).Contains (a + BitVec.ofNat 64 j) := (readSlot a n eq j fits).resolve_right (by
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact fun ret => entry.returnApart _ ret (socket_subset (region_offset _ entry.slotValid j fits)))
  by_cases openSocket : found s = closed <;>
    simp only [trace, openSocket, if_true, if_false, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    repeat' first | rcases member with member | member
  all_goals
    try subst e
    refine event_grant entry _ _ _ _ ?_ ?_ ?_
    · intro a n eq j fits
      first | exact readSlot a n eq j fits | exact readReturn a n eq j fits | contradiction
    · intro a n eq j fits
      first | exact writeSlot a n eq j fits | contradiction
    · intro v eq
      cases eq <;> exact ⟨rfl, callGrant openSocket⟩

theorem stored_closed (m : Mem) (p : Val) :
    (m.writeSize .q p closed).readSize .q p = closed := by
  simp [Mem.writeSize, Mem.readSize, Mem.writeN, Mem.readN, Mem.read, Mem.write,
    closed, Size.bytes, BitVec.add_assoc]

theorem result_slot (c : CloseCompletion) (s : Cpu) :
    (result c s).mem.readSize .q s.regs.rdi = closed := by
  change (finishInput c s).mem.readSize .q s.regs.rdi = closed
  rw [(finish_input_state c s).2.2]
  unfold finalMemory
  split
  · assumption
  · exact stored_closed _ _

theorem result_status (c : CloseCompletion) (s : Cpu) : (result c s).regs.rax = 0 := rfl

theorem result_abi {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) : Preserved s (result c s) := by
  have state := finish_input_state c s
  refine ⟨state.1.trans entry.live, (execute entry c).2, congrArg (· + 8) state.2.1, ?_⟩
  intro r untouched
  cases r <;> simp at untouched
  all_goals
    unfold result finishInput
    split <;> rfl

theorem result_effects {g : Grants} {owned : Option Socket} {table : DescriptorTable} {s : Cpu}
    (entry : Entry g owned table s) (c : CloseCompletion) : Effects owned table s (result c s) (trace s) := by
  refine ⟨table_trace entry, table_match entry, ?_⟩
  unfold result finishInput
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Discv5.ShellClose.X86_64.Linux
