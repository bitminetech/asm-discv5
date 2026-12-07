import Proofs.Discv5SessionFindX86_64Run

namespace Discv5.SessionFind.X86_64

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
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · apply read_grant entry 10
    intro i hi
    have h := offset_in (context_valid entry) hi
    exact ⟨Or.inl h, (entry.contextReadable _ h).1⟩
  · exact event_grant entry 11
  · exact event_grant entry 12

private theorem restore_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ restoreTrace s) : Granted a s e := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_grant entry 33
  · exact read_grant entry 34 _ _ (read_stack entry 6 (by decide) (by decide))
  · exact read_grant entry 35 _ _ (read_stack entry 5 (by decide) (by decide))
  · exact read_grant entry 36 _ _ (read_stack entry 4 (by decide) (by decide))
  · exact read_grant entry 37 _ _ (read_stack entry 3 (by decide) (by decide))
  · exact read_grant entry 38 _ _ (read_stack entry 2 (by decide) (by decide))
  · exact read_grant entry 39 _ _ (read_stack entry 1 (by decide) (by decide))
  · apply read_grant entry 40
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
    (ep : Bool) {e : Access} (listed : e ∈ compareEvents s.rip (slotAddress (table s) index + fieldOffset ep) (peer s ep) (spillAddress s 8)) :
    Granted a s e := by
  apply blend_grant _ _ _ listed
  intro d hd
  let p := slotAddress (table s) index + fieldOffset ep
  change d ∈ Discv5.Model.ByteEqual.X86_64.expectedReads p (peer s ep) (spillAddress s 8 ) 32 at hd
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
      cases ep
      · have h := table_span entry within (off := 0) (width := 32) (by decide) j hj
        exact ⟨Or.inr (Or.inr (Or.inl h)), (entry.tableReadable _ h).1⟩
      · have h := table_span entry within (off := 32) (width := 32) (by decide) j hj
        exact ⟨Or.inr (Or.inr (Or.inl h)), (entry.tableReadable _ h).1⟩
    · change i < 1 at hi
      have zero : i = 0 := by omega
      subst i
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      cases ep
      · have h := offset_in entry.needleValid hj
        exact ⟨Or.inr (Or.inl h), (entry.needleReadable _ h).1⟩
      · have h := offset_in entry.endpointValid hj
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), (entry.endpointReadable _ h).1⟩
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

private theorem probe_granted {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (inside : index < slotCount) {e : Access} (listed : e ∈ probeTrace s index) : Granted a s e := by
  unfold probeTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl
    · apply read_grant entry 13
      intro i hi
      have h := table_span entry inside (off := 64) (width := 8) (by decide) i hi
      exact ⟨Or.inr (Or.inr (Or.inl h)), (entry.tableReadable _ h).1⟩
    · exact event_grant entry 14
  · split at tail
    next =>
      rcases List.mem_append.mp tail with id | ep
      · unfold idTrace at id
        rcases List.mem_append.mp id with block | last
        · rcases List.mem_append.mp block with before | call
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at before
            rcases before with rfl | rfl | rfl | rfl
            · exact event_grant entry 15
            · exact event_grant entry 16
            · exact event_grant entry 17
            · exact write_grant entry 18 8 (by decide) (by decide)
          · exact compare_grant entry inside false call
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
          rcases last with rfl | rfl
          · exact event_grant entry 19
          · exact event_grant entry 20
      · split at ep
        · unfold endpointTrace at ep
          rcases List.mem_append.mp ep with block | last
          · rcases List.mem_append.mp block with before | call
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at before
              rcases before with rfl | rfl | rfl | rfl
              · exact event_grant entry 21
              · exact event_grant entry 22
              · exact event_grant entry 23
              · exact write_grant entry 24 8 (by decide) (by decide)
            · exact compare_grant entry inside true call
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
            rcases last with rfl | rfl
            · exact event_grant entry 25
            · exact event_grant entry 26
        · contradiction
    next => contradiction

private theorem scan_granted {a : Authority} {s : Cpu} (entry : Entry a s) (index n : Nat)
    (bound : index + n ≤ slotCount) {e : Access} (listed : e ∈ scanTrace s index n) : Granted a s e := by
  induction n generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp listed
    exact event_grant entry 32
  | succ n ih =>
    have inside : index < slotCount := by omega
    unfold scanTrace at listed
    rcases List.mem_append.mp listed with probe | after
    · exact probe_granted entry inside probe
    · split at after
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with rfl | rfl
        · exact event_grant entry 27
        · exact event_grant entry 28
      · rcases List.mem_append.mp after with next | tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at next
          rcases next with rfl | rfl | rfl
          · exact event_grant entry 29
          · exact event_grant entry 30
          · exact event_grant entry 31
        · exact ih (index + 1) (by omega) tail

theorem trace_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ fullTrace s) : Granted a s e := by
  unfold fullTrace at listed
  rcases List.mem_append.mp listed with head | tail
  · rcases List.mem_append.mp head with prep | scan
    · exact prepare_granted entry prep
    · exact scan_granted entry 0 slotCount (by decide) scan
  · exact restore_granted entry tail

end Discv5.SessionFind.X86_64
