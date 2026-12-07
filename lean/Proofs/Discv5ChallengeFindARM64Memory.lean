import Proofs.Discv5ChallengeFindARM64Loans

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees savedBytes saved_length write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

def spilled (s : State) : Memory := s.mem.writeBytes (stack s).base (savedBytes s 6)

def clearedMemory (s : State) (indices : List Nat) : Memory :=
  indices.foldl (clearSent s) (spilled s)

theorem table_offset_nat {s : State} (entry : Entry s) {i off : Nat}
    (listed : i < slotCount) (within : off < slotSize) :
    (slotAddress (table s) i + BitVec.ofNat 64 off).toNat = (table s).toNat + i * slotSize + off := by
  have tableFits := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at tableFits
  unfold slotCount slotSize at *
  unfold slotAddress slotSize
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i * 136 < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : (table s).toNat + i * 136 < 2^64),
    Nat.mod_eq_of_lt (by omega : (table s).toNat + i * 136 + off < 2^64)]

theorem sent_valid {s : State} (entry : Entry s) {i : Nat} (listed : i < slotCount) :
    (sentLoan s i).Valid := by
  have valid := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at valid
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 ≤ 2^64
  rw [table_offset_nat entry listed (by decide)]
  unfold slotCount slotSize at *
  omega

theorem sent_inside_table {s : State} (entry : Entry s) {i : Nat} (listed : i < slotCount)
    {a : Address} (inside : (sentLoan s i).Contains a) : (tableLoan s).Contains a := by
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤ a.toNat ∧
    a.toNat < (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide)] at inside
  change (table s).toNat ≤ a.toNat ∧ a.toNat < (table s).toNat + slotCount * slotSize
  unfold slotCount slotSize at *
  omega

theorem sent_disjoint {s : State} (entry : Entry s) {i j : Nat}
    (listed : i < slotCount) (other : j < slotCount) (different : i ≠ j) :
    (sentLoan s i).Disjoint (sentLoan s j) := by
  intro a ha hb
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤ a.toNat ∧
    a.toNat < (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at ha
  change (slotAddress (table s) j + BitVec.ofNat 64 64).toNat ≤ a.toNat ∧
    a.toNat < (slotAddress (table s) j + BitVec.ofNat 64 64).toNat + 8 at hb
  rw [table_offset_nat entry listed (by decide)] at ha
  rw [table_offset_nat entry other (by decide)] at hb
  unfold slotSize at *
  omega

theorem sent_avoids_fields {s : State} (entry : Entry s) {i j off : Nat}
    (listed : i < slotCount) (other : j < slotCount) (field : off < 64) :
    ¬ (sentLoan s i).Contains (slotAddress (table s) j + BitVec.ofNat 64 off) := by
  intro inside
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤
      (slotAddress (table s) j + BitVec.ofNat 64 off).toNat ∧
    (slotAddress (table s) j + BitVec.ofNat 64 off).toNat <
      (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide), table_offset_nat entry other (by unfold slotSize; omega)] at inside
  unfold slotSize at *
  omega

theorem clear_cell {s : State} (entry : Entry s) {m : Memory} {i : Nat} (listed : i < slotCount)
    {p : Address} (outside : ¬(sentLoan s i).Contains p) :
    (clearSent s m i).cells p = m.cells p := by
  rw [clearSent, write64_bytes]
  apply writeBytes_outside
  rintro ⟨n, hn, rfl⟩
  apply outside
  exact offset_in (sent_valid entry listed) (by change n < 8; exact hn)

theorem clearedMemory_add (s : State) (indices : List Nat) (i : Nat) :
    clearedMemory s (indices ++ [i]) = clearSent s (clearedMemory s indices) i := by
  simp [clearedMemory, List.foldl_append]

theorem cleared_cell {s : State} (entry : Entry s) (indices : List Nat) {p : Address}
    (listed : ∀ i ∈ indices, i < slotCount)
    (outside : ∀ i ∈ indices, ¬(sentLoan s i).Contains p) :
    (clearedMemory s indices).cells p = (spilled s).cells p := by
  have walk (xs : List Nat) (start : Memory)
      (valid : ∀ i ∈ xs, i < slotCount) (untouched : ∀ i ∈ xs, ¬(sentLoan s i).Contains p) :
      (xs.foldl (clearSent s) start).cells p = start.cells p := by
    induction xs generalizing start with
    | nil => rfl
    | cons i tail ih =>
      change (tail.foldl (clearSent s) (clearSent s start i)).cells p = start.cells p
      rw [ih _ (fun j hj => valid j (List.mem_cons_of_mem i hj))
        (fun j hj => untouched j (List.mem_cons_of_mem i hj))]
      exact clear_cell entry (valid i List.mem_cons_self) (untouched i List.mem_cons_self)
  exact walk indices _ listed outside

structure MemoryFrame (s : State) (m : Memory) : Prop where
  history : ∃ indices, (∀ i ∈ indices, i < slotCount) ∧ m = clearedMemory s indices

theorem MemoryFrame.initial (s : State) : MemoryFrame s (spilled s) :=
  ⟨[], by simp, rfl⟩

theorem MemoryFrame.clear {s : State} (frame : MemoryFrame s m) {i : Nat} (listed : i < slotCount) :
    MemoryFrame s (clearSent s m i) := by
  obtain ⟨indices, valid, rfl⟩ := frame.history
  exact ⟨indices ++ [i], by
    intro j h
    rcases List.mem_append.mp h with before | new
    · exact valid j before
    · simpa using List.mem_singleton.mp new ▸ listed,
    (clearedMemory_add s indices i).symm⟩

theorem MemoryFrame.cell {s : State} (entry : Entry s) (frame : MemoryFrame s m) {p : Address}
    (outside : ∀ i < slotCount, ¬ (sentLoan s i).Contains p) :
    m.cells p = (spilled s).cells p := by
  obtain ⟨indices, valid, rfl⟩ := frame.history
  exact cleared_cell entry indices valid (fun i h => outside i (valid i h))

theorem MemoryFrame.perm {s : State} (frame : MemoryFrame s m) (p : Address) (n : Nat)
    (flag : Option Perm → Bool) : m.allPerm flag p n = s.mem.allPerm flag p n := by
  obtain ⟨indices, _, rfl⟩ := frame.history
  have walk (xs : List Nat) (start : Memory) :
      (xs.foldl (clearSent s) start).allPerm flag p n = start.allPerm flag p n := by
    induction xs generalizing start with
    | nil => rfl
    | cons i tail ih =>
      change (tail.foldl (clearSent s) (clearSent s start i)).allPerm flag p n = start.allPerm flag p n
      rw [ih, clearSent, write64_bytes, writeBytes_allPerm]
  exact (walk indices _).trans (writeBytes_allPerm _ _ _ _ _ _)

theorem MemoryFrame.caller {s : State} (entry : Entry s) (frame : MemoryFrame s m) :
    ImageLoaded s.pc m := by
  have loaded : ImageLoaded s.pc (spilled s) :=
    caller_image_after_pushes entry (by rw [saved_length]; decide)
  intro i
  obtain ⟨align, exec, word⟩ := loaded i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec at exec ⊢
    simpa only [spilled, writeBytes_allPerm, frame.perm] using exec
  · apply Eq.trans (read32_agrees (before := spilled s) ?_) word
    intro j hj
    apply frame.cell entry
    intro k hk inside
    refine entry.sentCaller k hk _ inside ?_
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.callerValid (by change 4 * i.val + j < 260; have := i.isLt; omega)

theorem MemoryFrame.callee {s : State} (entry : Entry s) (frame : MemoryFrame s m) :
    Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) m := by
  have loaded : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) (spilled s) :=
    callee_image_after_pushes entry (by rw [saved_length]; decide)
  intro i inside
  obtain ⟨align, exec, word⟩ := loaded i inside
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec at exec ⊢
    simpa only [spilled, writeBytes_allPerm, frame.perm] using exec
  · apply Eq.trans (read32_agrees (before := spilled s) ?_) word
    intro j hj
    apply frame.cell entry
    intro k hk hit
    refine entry.sentCallee k hk _ hit ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.calleeValid (by change i < 11 at inside; change 4*i+j < 44; omega)

theorem MemoryFrame.stackWord {s : State} (entry : Entry s) (frame : MemoryFrame s m)
    (off : Nat) (within : off + 8 ≤ 96) :
    let a := (stack s).base + BitVec.ofNat 64 off
    m.canRead a 8 = (spilled s).canRead a 8 ∧ m.read64 a = (spilled s).read64 a := by
  have same (j : Nat) (inside : j < 8) :
      m.cells ((stack s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        (spilled s).cells ((stack s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    apply frame.cell entry
    intro i listed hit
    apply entry.stackTable _ (sent_inside_table entry listed hit)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change off + j < 96; omega)
  exact ⟨canRead_same _ _ same, read64_same _ same⟩

theorem MemoryFrame.byte {s : State} (entry : Entry s) (frame : MemoryFrame s m) {p : Address}
    (outside : ∀ i < slotCount, ¬ (sentLoan s i).Contains p) :
    m.canRead p 1 = (spilled s).canRead p 1 ∧ m.read8 p = (spilled s).read8 p := by
  have cell := frame.cell entry outside
  refine ⟨canRead_same p 1 (fun j hj => ?_), ?_⟩
  · have zero : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using cell
  · unfold Memory.read8
    rw [cell]

theorem MemoryFrame.field {s : State} (entry : Entry s) (frame : MemoryFrame s m) {i j : Nat}
    (valid : i < slotCount) (field : j < 64) :
    let p := slotAddress (table s) i + BitVec.ofNat 64 j
    m.canRead p 1 = (spilled s).canRead p 1 ∧ m.read8 p = (spilled s).read8 p :=
  frame.byte entry (fun _ hk => sent_avoids_fields entry hk valid field)

theorem MemoryFrame.needle {s : State} (entry : Entry s) (frame : MemoryFrame s m) {j : Nat} (hj : j < 32) :
    let p := ARM64.needle s + BitVec.ofNat 64 j
    m.canRead p 1 = (spilled s).canRead p 1 ∧ m.read8 p = (spilled s).read8 p :=
  frame.byte entry (fun i hi hit => entry.sentNeedle i hi _ hit (offset_in entry.needleValid hj))

theorem MemoryFrame.endpoint {s : State} (entry : Entry s) (frame : MemoryFrame s m) {j : Nat} (hj : j < 32) :
    let p := ARM64.endpoint s + BitVec.ofNat 64 j
    m.canRead p 1 = (spilled s).canRead p 1 ∧ m.read8 p = (spilled s).read8 p :=
  frame.byte entry (fun i hi hit => entry.sentEndpoint i hi _ hit (offset_in entry.endpointValid hj))

theorem MemoryFrame.slotField {s : State} (entry : Entry s) (frame : MemoryFrame s m) {i j : Nat}
    (valid : i < slotCount) (hj : j < 32) (ep : Bool) :
    let p := slotAddress (table s) i + fieldOffset ep + BitVec.ofNat 64 j
    m.canRead p 1 = (spilled s).canRead p 1 ∧ m.read8 p = (spilled s).read8 p := by
  cases ep
  · have h := frame.field entry valid (show j < 64 by omega)
    simpa only [fieldOffset, Bool.false_eq_true, if_false, BitVec.add_zero] using h
  · have h := frame.field entry valid (show 32 + j < 64 by omega)
    rw [fieldOffset, if_pos rfl, BitVec.add_assoc, show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    exact h

theorem clear_read_sent {s : State} (entry : Entry s) {m : Memory} {i j : Nat}
    (written : i < slotCount) (read : j < slotCount) :
    (clearSent s m i).read64 (sentAddress s j) = if j = i then 0 else m.read64 (sentAddress s j) := by
  by_cases eq : j = i
  · subst j
    rw [if_pos rfl]
    exact Discv5.Bucket.ARM64.read64_write64 m _ _
  · rw [if_neg eq]
    apply read64_same
    intro k hk
    apply clear_cell entry written
    intro inside
    exact sent_disjoint entry written read (Ne.symm eq) _ inside (offset_in (sent_valid entry read) hk)

theorem cleared_read_sent {s : State} (entry : Entry s) {j : Nat} (read : j < slotCount)
    (indices : List Nat) (listed : ∀ i ∈ indices, i < slotCount) :
    (clearedMemory s indices).read64 (sentAddress s j) = if j ∈ indices then 0 else (slotData s j).sent := by
  have walk (xs : List Nat) (start : Memory) (valid : ∀ i ∈ xs, i < slotCount) :
      (xs.foldl (clearSent s) start).read64 (sentAddress s j) =
        if j ∈ xs then 0 else start.read64 (sentAddress s j) := by
    induction xs generalizing start with
    | nil => simp
    | cons i tail ih =>
      change (tail.foldl (clearSent s) (clearSent s start i)).read64 (sentAddress s j) = _
      rw [ih _ (fun k hk => valid k (List.mem_cons_of_mem i hk)), clear_read_sent entry (valid i List.mem_cons_self) read]
      simp only [List.mem_cons]
      by_cases a : j = i <;> by_cases b : j ∈ tail <;> simp [a, b]
  rw [clearedMemory, walk indices _ listed]
  by_cases mem : j ∈ indices
  · rw [if_pos mem, if_pos mem]
  · rw [if_neg mem, if_neg mem]
    exact (marker_spill entry read).2

theorem MemoryFrame.sentReadable {s : State} (entry : Entry s) (frame : MemoryFrame s m)
    {j : Nat} (read : j < slotCount) : m.canRead (sentAddress s j) 8 = true := by
  have walk (xs : List Nat) (start : Memory) (h : start.canRead (sentAddress s j) 8 = true) :
      (xs.foldl (clearSent s) start).canRead (sentAddress s j) 8 = true := by
    induction xs generalizing start with
    | nil => exact h
    | cons i tail ih =>
      apply ih
      rw [clearSent, write64_bytes]
      exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ h
  obtain ⟨indices, _, rfl⟩ := frame.history
  exact walk indices _ (marker_spill entry read).1

end Discv5.ChallengeFind.ARM64
