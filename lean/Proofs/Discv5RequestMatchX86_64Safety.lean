import Proofs.Discv5RequestMatchX86_64Run

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem caller_fetch {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) :
    ∀ i < (instructionAt site).len, CodeRegion s (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      a.exec (sitePC s.rip site + BitVec.ofNat 64 i) := by
  have bound : ∀ k : Site, offsets[k.val]! + (instructionAt k).len ≤ Image.x86_64.length := by decide +kernel
  intro i within
  have b := bound site
  have h : (callerCode s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in entry.callerCodeValid
    change offsets[site.val]! + i < Image.x86_64.length
    omega
  exact ⟨Or.inl h, (entry.callerExecutable _ h).1⟩

private theorem grant {a : Authority} {s : Cpu} {e : Access}
    (fetch : ∀ i < e.length, CodeRegion s (e.pc + BitVec.ofNat 64 i) ∧ a.exec (e.pc + BitVec.ofNat 64 i))
    (read : ∀ q ∈ e.read, ∀ i < q.2,
      ReadRegion s (q.1 + BitVec.ofNat 64 i) ∧ a.read (q.1 + BitVec.ofNat 64 i))
    (write : ∀ q ∈ e.write, ∀ i < q.2,
      (stack s).Contains (q.1 + BitVec.ofNat 64 i) ∧ a.write (q.1 + BitVec.ofNat 64 i)) :
    Granted a s e :=
  ⟨fetch, fun p w h => read (p, w) h, fun p w h => write (p, w) h⟩

private theorem event_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) :
    Granted a s (event s.rip site) :=
  grant (caller_fetch entry site) (by simp [event]) (by simp [event])

private theorem read_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site)
    (p : Address) (w : Nat) (read : ∀ i < w,
      ReadRegion s (p + BitVec.ofNat 64 i) ∧ a.read (p + BitVec.ofNat 64 i)) :
    Granted a s (readEvent s.rip site p w) := by
  apply grant (caller_fetch entry site) _ (by simp [readEvent])
  intro q member
  have h : (p, w) = q := (Option.some.inj member)
  subst q
  exact read

private theorem write_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) (n : Nat)
    (positive : 0 < n) (fits : n ≤ 8) :
    Granted a s ⟨sitePC s.rip site, (instructionAt site).len, none, some (spillAddress s n, 8)⟩ := by
  apply grant (caller_fetch entry site) (by simp) _
  intro q member i inside
  have h : (spillAddress s n, 8) = q := Option.some.inj member
  subst q
  have address := slot_inside entry positive fits inside
  exact ⟨address, entry.stackWritable _ address⟩

private theorem read_stack {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat)
    (positive : 0 < n) (fits : n ≤ 8) (i : Nat) (inside : i < 8) :
    ReadRegion s (spillAddress s n + BitVec.ofNat 64 i) ∧ a.read (spillAddress s n + BitVec.ofNat 64 i) := by
  have h := slot_inside entry positive fits inside
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), (entry.stackReadable _ h).1⟩

private theorem prepare_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ prepareTrace s) : Granted a s e := by
  have origin : prologueTrace s 6 =
      [⟨sitePC s.rip 0, 1, none, some (spillAddress s 1, 8)⟩,
       ⟨sitePC s.rip 1, 1, none, some (spillAddress s 2, 8)⟩,
       ⟨sitePC s.rip 2, 2, none, some (spillAddress s 3, 8)⟩,
       ⟨sitePC s.rip 3, 2, none, some (spillAddress s 4, 8)⟩,
       ⟨sitePC s.rip 4, 2, none, some (spillAddress s 5, 8)⟩,
       ⟨sitePC s.rip 5, 2, none, some (spillAddress s 6, 8)⟩] := rfl
  unfold prepareTrace at listed
  rw [origin] at listed
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact write_grant entry 0 1 (by decide) (by decide)
  · exact write_grant entry 1 2 (by decide) (by decide)
  · exact write_grant entry 2 3 (by decide) (by decide)
  · exact write_grant entry 3 4 (by decide) (by decide)
  · exact write_grant entry 4 5 (by decide) (by decide)
  · exact write_grant entry 5 6 (by decide) (by decide)
  · exact event_grant entry 6
  · exact event_grant entry 7
  · exact event_grant entry 8
  · exact event_grant entry 9
  · exact event_grant entry 10
  · apply read_grant entry 11
    intro i hi
    have h := offset_in (context_valid entry) hi
    exact ⟨Or.inl h, (entry.contextReadable _ h).1⟩
  · exact event_grant entry 12
  · exact event_grant entry 13

private theorem restore_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ restoreTrace s) : Granted a s e := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_grant entry 39
  · exact read_grant entry 40 _ _ (read_stack entry 6 (by decide) (by decide))
  · exact read_grant entry 41 _ _ (read_stack entry 5 (by decide) (by decide))
  · exact read_grant entry 42 _ _ (read_stack entry 4 (by decide) (by decide))
  · exact read_grant entry 43 _ _ (read_stack entry 3 (by decide) (by decide))
  · exact read_grant entry 44 _ _ (read_stack entry 2 (by decide) (by decide))
  · exact read_grant entry 45 _ _ (read_stack entry 1 (by decide) (by decide))
  · apply read_grant entry 46
    intro i hi
    have h := offset_in entry.returnSlotValid hi
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))), (entry.returnReadable _ h).1⟩

private theorem callee_fetch {a : Authority} {s : Cpu} (entry : Entry a s)
    (site : CalleeSite) (i : Nat) (within : i < (Discv5.Model.ByteEqual.X86_64.instructionAt site).len) :
    let pc := Discv5.Model.ByteEqual.X86_64.sitePC (target s.rip) site
    CodeRegion s (pc + BitVec.ofNat 64 i) ∧ a.exec (pc + BitVec.ofNat 64 i) := by
  have bound : ∀ k : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[k.val]! +
      (Discv5.Model.ByteEqual.X86_64.instructionAt k).len ≤ Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by
    decide +kernel
  have b := bound site
  dsimp only
  have h : (calleeCode s).Contains
      (Discv5.Model.ByteEqual.X86_64.sitePC (target s.rip) site + BitVec.ofNat 64 i) := by
    unfold Discv5.Model.ByteEqual.X86_64.sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in entry.calleeCodeValid
    change Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + i < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
    omega
  exact ⟨Or.inr h, (entry.calleeExecutable _ h).1⟩

private theorem compare_grant {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat} (within : index < slotCount)
    (ep : Bool) {e : Access} (listed : e ∈ compareEvents s.rip (compareAddress s index ep) (compareQuery s ep) (spillAddress s 8)) :
    Granted a s e := by
  apply blend_grant _ _ _ listed
  intro d hd
  let p := compareAddress s index ep
  change d ∈ Discv5.Model.ByteEqual.X86_64.expectedReads p (compareQuery s ep) (spillAddress s 8) 32 at hd
  unfold Discv5.Model.ByteEqual.X86_64.expectedReads at hd
  rcases List.mem_append.mp hd with data | stack
  · obtain ⟨j, bound, candidates⟩ := List.mem_flatMap.mp data
    have hj := List.mem_range.mp bound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at candidates
    rcases candidates with rfl | rfl <;> intro i hi
    · change i < 1 at hi
      have zero : i = 0 := by omega
      subst i
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have h := compare_loan entry within ep j hj
      exact ⟨.inr (.inr (.inr (.inl h))), (entry.tableReadable _ h).1⟩
    · change i < 1 at hi
      have zero : i = 0 := by omega
      subst i
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      cases ep
      · have h := offset_in entry.idValid hj
        exact ⟨.inr (.inl h), (entry.idReadable _ h).1⟩
      · have h := offset_in (endpoint_valid entry) hj
        exact ⟨.inr (.inr (.inl h)), (entry.endpointReadable _ h).1⟩
  · obtain rfl := List.mem_singleton.mp stack
    exact read_stack entry 8 (by decide) (by decide)
where
  blend_grant (sites : List CalleeSite) (reads : List DataRead) (e : Access)
      (listed : e ∈ blend (target s.rip) sites reads)
      (data : ∀ d ∈ reads, ∀ i < (readAddress d).2,
        ReadRegion s ((readAddress d).1 + BitVec.ofNat 64 i) ∧ a.read ((readAddress d).1 + BitVec.ofNat 64 i)) :
      Granted a s e := by
    induction sites generalizing reads with
    | nil => contradiction
    | cons site sites ih =>
      unfold blend at listed
      split at listed
      · rcases List.mem_cons.mp listed with rfl | next
        · apply grant (callee_fetch entry site) _ (by simp)
          intro q member i hi
          simp only [Option.mem_def] at member
          obtain ⟨d, head, eq⟩ := Option.map_eq_some_iff.mp member
          subst q
          exact data d (List.mem_of_head? head) i hi
        · exact ih reads.tail next (fun d h => data d (List.mem_of_mem_tail h))
      · rcases List.mem_cons.mp listed with rfl | next
        · exact grant (callee_fetch entry site) (by simp) (by simp)
        · exact ih reads next data

private theorem field_grant {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) (site : Site) (off width : Nat) (fit : off + width ≤ slotSize) :
    Granted a s (fieldEvent s site index (BitVec.ofNat 64 off) width) := by
  apply read_grant entry site
  intro i hi
  have h := table_span entry inside fit i hi
  exact ⟨.inr (.inr (.inr (.inl h))), (entry.tableReadable _ h).1⟩

private theorem guard_granted {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) {e : Access} (listed : e ∈ guardTrace s index) : Granted a s e := by
  unfold guardTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · exact field_grant entry inside 14 124 1 (by decide)
    · exact event_grant entry 15
  · split at tail
    · rcases List.mem_append.mp tail with kind | requestId
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
        rcases kind with rfl | rfl | rfl
        · exact field_grant entry inside 16 125 1 (by decide)
        · exact event_grant entry 17
        · exact event_grant entry 18
      · split at requestId
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at requestId
          rcases requestId with rfl | rfl
          · exact field_grant entry inside 19 104 8 (by decide)
          · exact event_grant entry 20
        · contradiction
    · contradiction

private theorem node_granted {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) {e : Access} (listed : e ∈ nodeTrace s index) : Granted a s e := by
  unfold nodeTrace at listed
  rcases List.mem_append.mp listed with body | tail
  · rcases List.mem_append.mp body with start | child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl | rfl
      · exact event_grant entry 21
      · exact event_grant entry 22
      · exact event_grant entry 23
      · exact write_grant entry 24 8 (by decide) (by decide)
    · exact compare_grant entry inside false child
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact event_grant entry 25
    · exact event_grant entry 26

private theorem endpoint_granted {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) {e : Access} (listed : e ∈ endpointTrace s index) : Granted a s e := by
  unfold endpointTrace at listed
  rcases List.mem_append.mp listed with body | tail
  · rcases List.mem_append.mp body with start | child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl | rfl
      · exact event_grant entry 27
      · exact event_grant entry 28
      · exact event_grant entry 29
      · exact write_grant entry 30 8 (by decide) (by decide)
    · exact compare_grant entry inside true child
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · exact event_grant entry 31
    · exact event_grant entry 32

private theorem probe_granted {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) {e : Access} (listed : e ∈ probeTrace s index) : Granted a s e := by
  unfold probeTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · exact guard_granted entry inside head
  · split at tail
    · rcases List.mem_append.mp tail with node | ep
      · exact node_granted entry inside node
      · split at ep
        · exact endpoint_granted entry inside ep
        · contradiction
    · contradiction

private theorem scan_granted {a : Authority} {s : Cpu} (entry : Entry a s) (index n : Nat)
    (bound : index + n ≤ slotCount) {e : Access} (listed : e ∈ scanTrace s index n) : Granted a s e := by
  induction n generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp listed
    exact event_grant entry 38
  | succ n ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at listed
    rcases List.mem_append.mp listed with probe | after
    · exact probe_granted entry inside probe
    · split at after
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with rfl | rfl
        · exact event_grant entry 33
        · exact event_grant entry 34
      · rcases List.mem_append.mp after with next | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact event_grant entry 35
          · exact event_grant entry 36
          · exact event_grant entry 37
        · exact ih (index + 1) (by omega) tail

theorem trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ fullTrace s) : Granted a s e := by
  unfold fullTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · rcases List.mem_append.mp head with prep | scan
    · exact prepare_granted entry prep
    · exact scan_granted entry 0 slotCount (by decide) scan
  · exact restore_granted entry tail

end Discv5.RequestMatch.X86_64
