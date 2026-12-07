import Proofs.Discv5ReqidOutX86_64Call
import Requirements.Discv5ReqidOutX86_64

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private def CodeRegion (s : Cpu) (a : Address) : Prop :=
  (callerCode s).Contains a ∨ (calleeCode s).Contains a

private def ReadRegion (s : Cpu) (a : Address) : Prop :=
  (input s).Contains a ∨ (lengthLoan s).Contains a ∨ (stack s).Contains a ∨ (returnSlot s).Contains a

private theorem caller_fetch {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) :
    ∀ i < (instructionAt site).len, CodeRegion s (sitePC s.rip site + BitVec.ofNat 64 i) ∧
      a.executable (sitePC s.rip site + BitVec.ofNat 64 i) := by
  have bound : ∀ k : Site, offsets[k.val]! + (instructionAt k).len ≤ Image.x86_64.length := by decide +kernel
  intro i within
  have b := bound site
  have h : (callerCode s).Contains (sitePC s.rip site + BitVec.ofNat 64 i) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in entry.callerCodeValid
    change offsets[site.val]! + i < Image.x86_64.length
    omega
  exact ⟨Or.inl h, entry.callerExecutable _ h⟩

private theorem grant {a : Authority} {s : Cpu} {e : Access}
    (positive : 0 < e.length)
    (fetch : ∀ i < e.length, CodeRegion s (e.pc + BitVec.ofNat 64 i) ∧ a.executable (e.pc + BitVec.ofNat 64 i))
    (read : ∀ q ∈ e.read, ∀ i < q.2,
      ReadRegion s (q.1 + BitVec.ofNat 64 i) ∧ a.readable (q.1 + BitVec.ofNat 64 i))
    (write : ∀ q ∈ e.write, ∀ i < q.2,
      (stack s).Contains (q.1 + BitVec.ofNat 64 i) ∧ a.writable (q.1 + BitVec.ofNat 64 i)) :
    Granted a s e :=
  ⟨positive, fetch, fun p w h => read (p, w) h,
    fun p w h i hi => ⟨Or.inr (write (p, w) h i hi).1, (write (p, w) h i hi).2⟩⟩

private theorem length_positive (site : Site) : 0 < (instructionAt site).len :=
  (by decide +kernel : ∀ i : Site, 0 < (instructionAt i).len) site

private theorem event_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site) :
    Granted a s (event s.rip site) :=
  grant (length_positive site) (caller_fetch entry site) (by simp [event]) (by simp [event])

private theorem read_grant {a : Authority} {s : Cpu} (entry : Entry a s) (site : Site)
    (p : Address) (w : Nat) (read : ∀ i < w,
      ReadRegion s (p + BitVec.ofNat 64 i) ∧ a.readable (p + BitVec.ofNat 64 i)) :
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
    ReadRegion s (spillAddress s n + BitVec.ofNat 64 i) ∧ a.readable (spillAddress s n + BitVec.ofNat 64 i) := by
  have h := slot_inside entry positive fits inside
  exact ⟨Or.inr (Or.inr (Or.inl h)), entry.stackReadable _ h⟩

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
  · apply read_grant entry 10
    intro i hi
    have h := offset_in (length_valid entry) hi
    exact ⟨Or.inr (Or.inl h), entry.lengthReadable _ h⟩

theorem restore_granted {a : Authority} {s : Cpu} (entry : Entry a s) {e : Access}
    (listed : e ∈ restoreTrace s) : Granted a s e := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact event_grant entry 12
  · exact read_grant entry 13 _ _ (read_stack entry 6 (by decide) (by decide))
  · exact read_grant entry 14 _ _ (read_stack entry 5 (by decide) (by decide))
  · exact read_grant entry 15 _ _ (read_stack entry 4 (by decide) (by decide))
  · exact read_grant entry 16 _ _ (read_stack entry 3 (by decide) (by decide))
  · exact read_grant entry 17 _ _ (read_stack entry 2 (by decide) (by decide))
  · exact read_grant entry 18 _ _ (read_stack entry 1 (by decide) (by decide))
  · apply read_grant entry 19
    intro i hi
    have h := offset_in entry.returnSlotValid hi
    exact ⟨Or.inr (Or.inr (Or.inr h)), entry.returnReadable _ h⟩

theorem call_granted {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    Granted auth s (callEvent s) :=
  write_grant entry 11 8 (by decide) (by decide)

theorem adapt_granted {auth : Authority} {initial s : Cpu}
    (raw : Arguments initial s) (args : ChildArgs initial s) (e : RLPBytes.X86_64.Access)
    (permit : RLPBytes.X86_64.Granted auth (childState initial s) e) : Granted auth initial (adapt e) := by
  obtain ⟨width, code, read, write⟩ := permit
  refine ⟨width, fun i hi => ⟨Or.inr (code i hi).1, (code i hi).2⟩, ?_, ?_⟩
  · intro p w h i hi
    obtain ⟨inRegion, allowed⟩ := read p w h i hi
    refine ⟨?_, allowed⟩
    rcases inRegion with src | ret
    · exact Or.inl (child_input args ▸ src)
    · have addr : (Region.mk (spillAddress initial 8) 8).Contains (p + BitVec.ofNat 64 i) := by
        unfold RLPBytes.X86_64.returnSlot at ret
        rwa [entered_stack raw] at ret
      exact Or.inr (Or.inr (Or.inl (nested_inside addr)))
  · intro p w h i hi
    cases writes : e.write with
    | none => simp [adapt, writes] at h
    | some pair =>
      obtain ⟨address, byte⟩ := pair
      have equal : (address, 1) = (p, w) := Option.some.inj (by simpa only [adapt, writes, Option.map_some] using h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
      obtain ⟨inside, allowed⟩ := write address byte writes
      rw [child_output args] at inside
      have zero : i = 0 := by omega
      simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (Or.inl inside : (output initial).Contains address ∨ (stack initial).Contains address) allowed

end Discv5.ReqidOut.X86_64
