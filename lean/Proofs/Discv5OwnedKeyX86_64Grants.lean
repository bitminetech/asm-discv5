import Proofs.Discv5OwnedKeyX86_64Scan
import Proofs.Discv5OwnedKeyX86_64Restore
import Requirements.Discv5OwnedKeyX86_64

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private def CodeRegion (s : Cpu) (a : Address) : Prop :=
  (callerCode s).Contains a ∨ (calleeCode s).Contains a

private def ReadRegion (s : Cpu) (a : Address) : Prop :=
  (input s).Contains a ∨ (metadata s).Contains a ∨ (names s).Contains a ∨
    (stack s).Contains a ∨ (returnSlot s).Contains a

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
    (positive : 0 < e.length)
    (fetch : ∀ i < e.length, CodeRegion s (e.pc + BitVec.ofNat 64 i) ∧ a.exec (e.pc + BitVec.ofNat 64 i))
    (read : ∀ q ∈ e.read, ∀ i < q.2,
      ReadRegion s (q.1 + BitVec.ofNat 64 i) ∧ a.read (q.1 + BitVec.ofNat 64 i))
    (write : ∀ q ∈ e.write, ∀ i < q.2,
      (stack s).Contains (q.1 + BitVec.ofNat 64 i) ∧ a.write (q.1 + BitVec.ofNat 64 i)) :
    Granted a s e :=
  ⟨positive, fetch, fun p w h => read (p, w) h, fun p w h => write (p, w) h⟩

private theorem length_positive (site : Site) : 0 < (instructionAt site).len :=
  (by decide +kernel : ∀ i : Site, 0 < (instructionAt i).len) site

private theorem event_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) :
    Granted a s (event s.rip site) :=
  grant (length_positive site) (caller_fetch entry site) (by simp [event]) (by simp [event])

private theorem read_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site)
    (p : Address) (w : Nat) (read : ∀ i < w,
      ReadRegion s (p + BitVec.ofNat 64 i) ∧ a.read (p + BitVec.ofNat 64 i)) :
    Granted a s (readEvent s.rip site p w) := by
  apply grant (length_positive site) (caller_fetch entry site) _ (by simp [readEvent])
  intro q member
  have h : (p, w) = q := (Option.some.inj member)
  subst q
  exact read

private theorem write_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) (n : Nat)
    (positive : 0 < n) (fits : n ≤ 8) :
    Granted a s ⟨sitePC s.rip site, (instructionAt site).len, none, some (spillAddress s n, 8)⟩ := by
  apply grant (length_positive site) (caller_fetch entry site) (by simp) _
  intro q member i inside
  have h : (spillAddress s n, 8) = q := Option.some.inj member
  subst q
  have address := slot_inside entry positive fits inside
  exact ⟨address, entry.stackWritable _ address⟩

private theorem read_stack {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat)
    (positive : 0 < n) (fits : n ≤ 8) (i : Nat) (inside : i < 8) :
    ReadRegion s (spillAddress s n + BitVec.ofNat 64 i) ∧ a.read (spillAddress s n + BitVec.ofNat 64 i) := by
  have h := slot_inside entry positive fits inside
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), (entry.stackReadable _ h).1⟩

theorem prepare_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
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
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
theorem restore_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ restoreTrace s) : Granted a s e := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_grant entry 26
  · exact read_grant entry 27 _ _ (read_stack entry 6 (by decide) (by decide))
  · exact read_grant entry 28 _ _ (read_stack entry 5 (by decide) (by decide))
  · exact read_grant entry 29 _ _ (read_stack entry 4 (by decide) (by decide))
  · exact read_grant entry 30 _ _ (read_stack entry 3 (by decide) (by decide))
  · exact read_grant entry 31 _ _ (read_stack entry 2 (by decide) (by decide))
  · exact read_grant entry 32 _ _ (read_stack entry 1 (by decide) (by decide))
  · apply read_grant entry 33
    intro i hi
    have h := offset_in entry.returnSlotValid hi
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), (entry.returnReadable _ h).1⟩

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

private theorem child_length_positive (site : CalleeSite) :
    0 < (Discv5.Model.ByteEqual.X86_64.instructionAt site).len :=
  (by decide +kernel : ∀ i : CalleeSite, 0 < (Discv5.Model.ByteEqual.X86_64.instructionAt i).len) site

private theorem compare_granted {a : Authority} {s : Cpu} (entry : Entry a s) (candidate : Candidate)
    (same : keyLength s = BitVec.ofNat 64 (count candidate)) {e : Access}
    (listed : e ∈ compareEvents s.rip (key s) (nameAddress s candidate) (spillAddress s 8) (count candidate)) :
    Granted a s e := by
  apply blend_grant _ _ _ listed
  intro d hd
  unfold Discv5.Model.ByteEqual.X86_64.expectedReads at hd
  rcases List.mem_append.mp hd with data | stack
  · obtain ⟨j, bound, candidates⟩ := List.mem_flatMap.mp data
    have hj := List.mem_range.mp bound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at candidates
    rcases candidates with rfl | rfl <;> intro i hi
    · change i < 1 at hi
      have zero : i = 0 := by omega
      subst i
      change ReadRegion s (key s + BitVec.ofNat 64 j + 0#64) ∧ a.read (key s + BitVec.ofNat 64 j + 0#64)
      rw [BitVec.add_zero]
      have fits : j < (input s).size := input_size same ▸ hj
      have h := offset_in entry.inputValid fits
      exact ⟨.inl h, (entry.inputReadable _ h).1⟩
    · change i < 1 at hi
      have zero : i = 0 := by omega
      subst i
      change ReadRegion s (nameAddress s candidate + BitVec.ofNat 64 j + 0#64) ∧
        a.read (nameAddress s candidate + BitVec.ofNat 64 j + 0#64)
      rw [BitVec.add_zero]
      unfold nameAddress
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit : start candidate + j < (names s).size := by
        change start candidate + j < Image.names.length
        have span := table_bounds candidate
        omega
      have h := offset_in (names_valid entry) fit
      exact ⟨.inr (.inr (.inl h)), (entry.namesReadable _ h).1⟩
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
        · apply grant (child_length_positive site) (callee_fetch entry site) _ (by simp)
          intro q member i hi
          simp only [Option.mem_def] at member
          obtain ⟨d, head, eq⟩ := Option.map_eq_some_iff.mp member
          subst q
          exact data d (List.mem_of_head? head) i hi
        · exact ih reads.tail next (fun d h => data d (List.mem_of_mem_tail h))
      · rcases List.mem_cons.mp listed with rfl | next
        · exact grant (child_length_positive site) (callee_fetch entry site) (by simp) (by simp)
        · exact ih reads next data



private theorem metadata_granted {a : Authority} {s : Cpu} (entry : Entry a s)
    (j : Candidate) (off : Nat) (fits : off < 2) (site : Site) :
    Granted a s (readEvent s.rip site (rowAddress s j.val + BitVec.ofNat 64 off) 1) := by
  apply read_grant entry
  intro i hi
  have zero : i = 0 := by omega
  subst i
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  unfold rowAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : 2 * j.val + off < (metadata s).size := by
    change 2 * j.val + off < 12
    have h := j.isLt
    omega
  have h := offset_in (metadata_valid entry) bound
  exact ⟨.inr (.inl h), (entry.metadataReadable _ h).1⟩

theorem probe_granted {a : Authority} {s : Cpu} (entry : Entry a s) (i : Candidate) {e : Access}
    (seen : e ∈ probeTrace s i) : Granted a s e := by
  unfold probeTrace at seen
  rcases List.mem_append.mp seen with before | after
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at before
    rcases before with rfl | rfl | rfl
    · exact metadata_granted entry i 1 (by decide) 11
    · exact event_grant entry 12
    · exact event_grant entry 13
  · split at after
    next present =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
      rcases after with ((rfl | rfl | rfl | rfl | rfl | rfl) | compared) | rfl | rfl
      · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          metadata_granted entry i 0 (by decide) 14
      · exact event_grant entry 15
      · exact event_grant entry 16
      · exact event_grant entry 17
      · exact event_grant entry 18
      · exact write_grant entry 19 8 (by decide) (by decide)
      · exact compare_granted entry i (beq_iff_eq.mp present) compared
      · exact event_grant entry 20
      · exact event_grant entry 21
    next _ => exact (List.not_mem_nil after).elim

theorem scan_granted {a : Authority} {s : Cpu} (entry : Entry a s) (n index : Nat) {e : Access}
    (seen : e ∈ scanTrace s index n) : Granted a s e := by
  induction n generalizing index with
  | zero =>
    obtain rfl := List.mem_singleton.mp seen
    exact event_grant entry 25
  | succ n ih =>
    unfold scanTrace at seen
    rcases List.mem_append.mp seen with probe | after
    · exact probe_granted entry _ probe
    · split at after
      · exact (List.not_mem_nil after).elim
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at after
        rcases after with (rfl | rfl | rfl) | next
        · exact event_grant entry 22
        · exact event_grant entry 23
        · exact event_grant entry 24
        · exact ih _ next

end Discv5.OwnedKey.X86_64
