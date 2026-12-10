import Proofs.Discv5SessionPutX86_64FindAdjust
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def ScanPC (s : Cpu) (e : Access) : Prop := e.pc ≠ sitePC s.rip 6 ∧ e.pc ≠ sitePC s.rip 33

theorem blend_pc (base : Address) (sites : List CalleeSite) (reads : List DataRead)
    {e : Access} (member : e ∈ blend base sites reads) :
    ∃ site ∈ sites, e.pc = Discv5.Model.ByteEqual.X86_64.sitePC base site := by
  induction sites generalizing reads with
  | nil => simp [blend] at member
  | cons site sites ih =>
    unfold blend at member
    split at member
    · simp only [List.mem_cons] at member
      rcases member with rfl | later
      · exact ⟨site, List.mem_cons_self .., rfl⟩
      · obtain ⟨j, inSites, pc⟩ := ih _ later
        exact ⟨j, List.mem_cons_of_mem _ inSites, pc⟩
    · simp only [List.mem_cons] at member
      rcases member with rfl | later
      · exact ⟨site, List.mem_cons_self .., rfl⟩
      · obtain ⟨j, inSites, pc⟩ := ih _ later
        exact ⟨j, List.mem_cons_of_mem _ inSites, pc⟩

theorem compare_scan_pc {a : Authority} {s : Cpu} (entry : Entry a s) (left right stk : Address)
    {e : Access} (member : e ∈ compareEvents s.rip left right stk) : ScanPC s e := by
  obtain ⟨site, _, pc⟩ := blend_pc _ _ _ member
  have lengths : ∀ j : CalleeSite, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! <
      Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  have inside : (calleeCode s).Contains e.pc := by
    rw [pc]
    exact offset_in entry.calleeCodeValid (lengths site)
  constructor <;> intro eq
  · exact entry.separateCode _ inside (eq ▸ site_inside entry (6 : Site))
  · exact entry.separateCode _ inside (eq ▸ site_inside entry (33 : Site))

theorem scan_site (s : Cpu) (site : Site) (lo : 13 ≤ site.val) (hi : site.val ≤ 32) :
    sitePC s.rip site ≠ sitePC s.rip 6 ∧ sitePC s.rip site ≠ sitePC s.rip 33 := by
  have certificate : ∀ i : Site, 13 ≤ i.val → i.val ≤ 32 →
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (BitVec.ofNat 64 offsets[6]!) ∧
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (BitVec.ofNat 64 offsets[33]!) := by decide +kernel
  obtain ⟨a,b⟩ := certificate site lo hi
  constructor <;> intro eq
  · apply a
    simp only [sitePC] at eq
    rw [BitVec.add_comm s.rip _, BitVec.add_comm s.rip _] at eq
    exact (BitVec.add_left_inj s.rip).mp eq
  · apply b
    simp only [sitePC] at eq
    rw [BitVec.add_comm s.rip _, BitVec.add_comm s.rip _] at eq
    exact (BitVec.add_left_inj s.rip).mp eq

theorem id_scan_pc {a : Authority} {s : Cpu} (entry : Entry a s) (p : Address) :
    ∀ e ∈ idTrace s p, ScanPC s e := by
  intro e listed
  simp only [idTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | member | rfl | rfl
  all_goals try { exact scan_site s _ (by decide) (by decide) }
  exact compare_scan_pc entry _ _ _ member

theorem endpoint_scan_pc {a : Authority} {s : Cpu} (entry : Entry a s) (p : Address) :
    ∀ e ∈ endpointTrace s p, ScanPC s e := by
  intro e listed
  simp only [endpointTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | member | rfl | rfl
  all_goals try { exact scan_site s _ (by decide) (by decide) }
  exact compare_scan_pc entry _ _ _ member

theorem probe_scan_pc {a : Authority} {s : Cpu} (entry : Entry a s) (i : Nat) :
    ∀ e ∈ probeTrace s i, ScanPC s e := by
  intro e listed
  unfold probeTrace at listed
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with (rfl | rfl) | later
  · exact scan_site s _ (by decide) (by decide)
  · exact scan_site s _ (by decide) (by decide)
  · split at later
    · simp only [List.mem_append] at later
      rcases later with id | ep
      · exact id_scan_pc entry _ e id
      · split at ep
        · exact endpoint_scan_pc entry _ e ep
        · simp at ep
    · simp at later

theorem scan_pc {a : Authority} {s : Cpu} (entry : Entry a s) (index count : Nat) :
    ∀ e ∈ scanTrace s index count, ScanPC s e := by
  induction count generalizing index with
  | zero =>
    intro e member
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    subst e
    exact scan_site s _ (by decide) (by decide)
  | succ n ih =>
    intro e listed
    unfold scanTrace at listed
    simp only [List.mem_append] at listed
    rcases listed with probe | later
    · exact probe_scan_pc entry index e probe
    · split at later
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at later
        rcases later with rfl | rfl <;> exact scan_site s _ (by decide) (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at later
        rcases later with (rfl | rfl | rfl) | rest
        all_goals try { exact scan_site s _ (by decide) (by decide) }
        exact ih (index + 1) e rest
end Discv5.SessionFind.X86_64
