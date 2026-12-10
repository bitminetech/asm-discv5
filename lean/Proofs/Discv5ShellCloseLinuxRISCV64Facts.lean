import Proofs.Discv5ShellCloseLinuxRISCV64Concurrent

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM writeRAM_outside)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option Elab.async false

theorem complete {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {c : Completion} {s t : Machine} {events : List Observation}
    (entry : Entry place owned table s) (done : Finished c s t events) :
    events = trace place s ∧ t.regs.get? .x10 = some 0#64 ∧ Stable place (pc s) s t ∧
      MemoryResult place s t := by
  obtain ⟨u, observed, stop, status, stable, memory⟩ := execute c entry
  obtain ⟨rfl, traceEq⟩ := done.1.unique observed.replay done.2 stop
  exact ⟨traceEq, status, stable, memory⟩

private theorem open_word {socket : Socket} {table : DescriptorTable} (valid : Owns table (some socket)) :
    socket.fd ≠ closed := by
  intro eq
  have width := valid.1
  rw [eq] at width
  exact (show ¬ closed.toNat < 2^31 by decide) width

theorem table_trace {owned : Option Socket} {table : DescriptorTable} {place : Placement} {s : Machine}
    (entry : Entry place owned table s) :
    (trace place s).filterMap Observation.call = (owned.toList.map fun socket => ⟨57, socket.fd⟩) := by
  cases owned with
  | none => simp [trace, entry.slotValue, slot, quiet, readSocket, writeSocket, closeSocket]
  | some socket =>
    simp [trace, entry.slotValue, slot, open_word entry.owns, quiet, readSocket, writeSocket, closeSocket]

theorem table_match {owned : Option Socket} {table : DescriptorTable} {place : Placement} {s : Machine}
    (entry : Entry place owned table s) :
    nativeTable table (trace place s) = (reference table (next owned)).table := by
  unfold nativeTable
  rw [table_trace entry]
  cases owned with
  | none => rfl
  | some socket => simp [reference, next]; rfl

theorem delivered {owned : Option Socket} {table : DescriptorTable} {place : Placement} {s : Machine}
    (entry : Entry place owned table s) (c : Completion) : Delivered owned table c (trace place s) := by
  unfold Delivered
  cases owned with
  | none => exact ⟨table_trace entry, rfl, rfl⟩
  | some socket =>
    have detached : nativeTable table (trace place s) = release table socket := table_match entry
    refine ⟨table_trace entry, NativeClose.issue _ _ entry.owns, ?_, ?_, rfl, fun _ => rfl⟩
    · rw [detached]
      exact NativeClose.detach _ _ entry.owns
    · rw [detached]
      apply NativeClose.complete
      rw [release_owned]
      simp

theorem descriptor_prefix {owned : Option Socket} {table : DescriptorTable} {place : Placement} {s : Machine}
    {before after : List Observation} (entry : Entry place owned table s) (split : before ++ after = trace place s)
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

private theorem offsets_ne {base : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
  intro eq
  have values := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at values
  exact ne values

private theorem get_writeRAM (s : Machine) (p : Address) (width i : Nat) (bytes : BitVec (8 * width))
    (inside : i < width) (narrow : width ≤ 8) :
    (writeRAM s p width bytes).mem[(p + BitVec.ofNat 64 i).toNat]? =
      some ((bytes >>> (8 * i)).setWidth 8) := by
  unfold writeRAM
  change ((List.range width).foldl _ s.mem)[(p + BitVec.ofNat 64 i).toNat]? = _
  have listed : i ∈ List.range width := List.mem_range.mpr inside
  have small (j : Nat) (member : j ∈ List.range width) : j < 2^64 := by
    have h := List.mem_range.mp member
    omega
  have unique := List.nodup_range (n := width)
  generalize eq : List.range width = indices at listed small unique ⊢
  clear eq inside narrow
  induction indices generalizing s with
  | nil => simp at listed
  | cons j rest ih =>
    simp only [List.foldl_cons]
    let atIndex := fun k => (p + BitVec.ofNat 64 k).toNat
    let b := fun k => (bytes >>> (8 * k)).setWidth 8
    let next : Machine := {s with mem := s.mem.insert (atIndex j) (b j)}
    have tailSmall := fun k member => small k (List.mem_cons_of_mem j member)
    by_cases first : j = i
    · subst j
      have notTail := (List.nodup_cons.mp unique).1
      have same (k : Nat) (member : k ∈ rest) : atIndex k ≠ atIndex i :=
        fun equal => offsets_ne (tailSmall k member) (small i (List.mem_cons_self ..))
          (fun eq => notTail (eq ▸ member)) (BitVec.eq_of_toNat_eq equal)
      have unchanged : ∀ (ls : List Nat) (current : Machine),
          (∀ k ∈ ls, atIndex k ≠ atIndex i) →
          ((ls.foldl (fun mem k => mem.insert (atIndex k) (b k)) current.mem)[atIndex i]?) =
            current.mem[atIndex i]? := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons k ks recur =>
          intro current apart
          let after : Machine := {current with mem := current.mem.insert (atIndex k) (b k)}
          refine (recur after (fun n member => apart n (List.mem_cons_of_mem k member))).trans ?_
          change (current.mem.insert (atIndex k) (b k))[atIndex i]? = _
          rw [Std.ExtHashMap.getElem?_insert, if_neg (fun h => apart k (List.mem_cons_self ..) (beq_iff_eq.mp h))]
      refine (unchanged rest next same).trans ?_
      change (s.mem.insert (atIndex i) (b i))[atIndex i]? = _
      rw [Std.ExtHashMap.getElem?_insert, if_pos (beq_self_eq_true _)]
    · have tailListed := (List.mem_cons.mp listed).resolve_left (Ne.symm first)
      exact ih next tailListed tailSmall (List.nodup_cons.mp unique).2

private theorem mapped_congr {a b : LinuxMapping} (p : Address) (n : Nat)
    (same : ∀ i < n, a.byteAt (p + BitVec.ofNat 64 i) = b.byteAt (p + BitVec.ofNat 64 i)) :
    mappedBytes a p n = mappedBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : a.byteAt p = b.byteAt p := by simpa using same 0 (by omega)
    cases n with
    | zero => exact head
    | succ n =>
      have tail (i : Nat) (inside : i < n + 1) :
          a.byteAt (p + 1#64 + BitVec.ofNat 64 i) = b.byteAt (p + 1#64 + BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        exact same (1 + i) (by omega)
      rw [mappedBytes, mappedBytes, head, ih _ tail]

theorem trace_bound (place : Placement) (s : Machine) : (trace place s).length ≤ 9 := by
  by_cases h : found place s (input s) = closed <;> simp [trace, h]

theorem trace_public {place peer : Placement} {s t : Machine} (same : PublicEq place peer s t) :
    trace place s = trace peer t := by
  obtain ⟨code, ptr, _, slot⟩ := same
  unfold trace
  rw [slot, code, ptr]

private theorem event_grant {place : Placement} {owned : Option Socket} {table : DescriptorTable}
    {s : Machine} (entry : Entry place owned table s) (i : Slot)
    (rd wr : Option (Address × Nat)) (call : Option Call)
    (readAllowed : ∀ a n, rd = some (a,n) → Span (socketRegion (input s)) a n)
    (writeAllowed : ∀ a n, wr = some (a,n) → Span (socketRegion (input s)) a n)
    (callAllowed : ∀ v, call = some v → v.number = 57 ∧ ∃ socket,
      owned = some socket ∧ v.descriptor = socket.fd ∧ table socket.fd = some socket.identity) :
    Granted place s owned table {(quiet (pc s) i) with read := rd, write := wr, call := call} := by
  have wider {a : Address} (h : (socketRegion (input s)).Contains a) : (context (input s)).Contains a := by
    change (input s).toNat ≤ a.toNat ∧ a.toNat < (input s).toNat + 8 at h
    change (input s).toNat ≤ a.toNat ∧ a.toNat < (input s).toNat + 64
    omega
  refine ⟨?_, ?_, ?_, callAllowed⟩
  · intro a n member
    have span : Span (code (pc s)) a n :=
      covered_granules entry.codeValid entry.codeAligned (site_geometry i) (g := (a,n)) member
    exact ⟨span, fun j fits => entry.ram.execute _ (span j fits)⟩
  · intro a n equal
    have inside := readAllowed a n equal
    exact ⟨inside, fun j fits => entry.ram.readable _ (wider (inside j fits))⟩
  · intro a n equal
    have inside := writeAllowed a n equal
    exact ⟨inside, fun j fits => entry.ram.writable _ (wider (inside j fits))⟩

theorem all_granted {place : Placement} {owned : Option Socket} {table : DescriptorTable} {s : Machine}
    (entry : Entry place owned table s) (e : Observation) (member : e ∈ trace place s) :
    Granted place s owned table e := by
  have callGrant (openSocket : found place s (input s) ≠ closed) :
      ∃ socket, owned = some socket ∧ found place s (input s) = socket.fd ∧ table socket.fd = some socket.identity := by
    cases owned with
    | none => exact (openSocket entry.slotValue).elim
    | some socket => exact ⟨socket, rfl, entry.slotValue, entry.owns.2⟩
  have valid : (socketRegion (input s)).Valid := by
    have fit : (input s).toNat + 64 ≤ 2^64 := entry.contextValid
    change (input s).toNat + 8 ≤ 2^64
    omega
  have slotSpan (a : Address) (n : Nat) (eq : some (input s, 8) = some (a,n)) :
      Span (socketRegion (input s)) a n := by
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact fun i fits => offset_in_region valid fits
  by_cases openSocket : found place s (input s) = closed <;>
    simp only [trace, openSocket, if_true, if_false, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' first | rcases member with member | member
  all_goals
    try subst e
    refine event_grant entry _ _ _ _ ?_ ?_ ?_
    · intro a n eq
      first | exact slotSpan a n eq | contradiction
    · intro a n eq
      first | exact slotSpan a n eq | contradiction
    · intro v eq
      cases eq <;> exact ⟨rfl, callGrant openSocket⟩

private theorem closed_byte : ∀ i : Fin 8, ((closed >>> (8 * i.val)).setWidth 8) = 255 := by
  decide +kernel

private theorem closed_view (other : LinuxMapping) (a : Address) :
    mappedBytes {other with byteAt := fun _ => 255} a 8 = closed := by
  simp only [mappedBytes]
  decide +kernel

theorem slot_closed {place : Placement} {owned : Option Socket} {table : DescriptorTable} {s t : Machine}
    (entry : Entry place owned table s) (result : MemoryResult place s t) :
    found place t (input s) = closed := by
  by_cases empty : found place s (input s) = closed
  · have memory : t.mem = s.mem := by simpa only [MemoryResult, if_pos empty] using result
    apply Eq.trans (b := found place s (input s)) _ empty
    apply mapped_congr
    intro i fits
    simp only [contextView, memory]
  · have memory : t.mem = (writeRAM s (place.backing (input s)) 8 closed).mem := by
      simpa only [MemoryResult, if_neg empty] using result
    apply Eq.trans _ (closed_view place.executable (input s))
    apply mapped_congr
    intro i fits
    change t.mem[(place.backing (input s + BitVec.ofNat 64 i)).toNat]?.getD 0 = 255
    rw [memory, entry.ram.contiguous i fits, get_writeRAM _ _ 8 i closed fits (by decide)]
    exact closed_byte ⟨i, fits⟩

theorem result_frame {place : Placement} {owned : Option Socket} {table : DescriptorTable} {s t : Machine}
    (entry : Entry place owned table s) (result : MemoryResult place s t) (a : Address)
    (outside : ¬ OwnedByte place s a) : t.mem[a.toNat]? = s.mem[a.toNat]? := by
  by_cases empty : found place s (input s) = closed
  · rw [show t.mem = s.mem from by simpa [MemoryResult, empty] using result]
  · rw [show t.mem = (writeRAM s (place.backing (input s)) 8 closed).mem from by
        simpa [MemoryResult, empty] using result]
    apply writeRAM_outside
    intro i fit eq
    have valid : (socketRegion (input s)).Valid := by
      have full : (input s).toNat + 64 ≤ 2^64 := entry.contextValid
      change (input s).toNat + 8 ≤ 2^64
      omega
    exact outside ⟨_, offset_in_region valid fit, (entry.ram.contiguous i fit).trans eq.symm⟩

end Discv5.ShellClose.LinuxRISCV64
