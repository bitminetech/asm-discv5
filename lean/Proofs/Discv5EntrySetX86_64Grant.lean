import Proofs.Discv5EntrySetX86_64Native

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

def AllGranted (g : Grants) (s : Cpu) (events : List Event) : Prop := ∀ e ∈ events, Granted g s e

theorem AllGranted.append {g : Grants} {s : Cpu} {xs ys : List Event}
    (x : AllGranted g s xs) (y : AllGranted g s ys) : AllGranted g s (xs ++ ys) := by
  intro e seen
  exact (List.mem_append.mp seen).elim (x e) (y e)

theorem AllGranted.cons {g : Grants} {s : Cpu} {x : Event} {xs : List Event}
    (one : Granted g s x) (rest : AllGranted g s xs) : AllGranted g s (x :: xs) := by
  intro e seen
  rcases List.mem_cons.mp seen with rfl | h
  · exact one
  · exact rest e h

theorem AllGranted.nil (g : Grants) (s : Cpu) : AllGranted g s [] := fun _ seen => by cases seen

theorem code_span {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    Span (callerCode s) (sitePC s.rip i) (instructionAt i).len := by
  have fits : ∀ i : Site, offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length := by decide +kernel
  intro j hj
  unfold sitePC
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply offset_in (entry.textValid _ (by simp [codeRegions]))
  change offsets[i.val]! + j < Image.x86_64.length
  have h := fits i
  omega

theorem read_grant_span {g : Grants} {s : Cpu} (entry : Entry g s) {r : Region} {a : Address} {n : Nat}
    (loan : r ∈ readRegions s) (span : Span r a n) :
    ∃ r ∈ readRegions s, ∀ i < n, r.Contains (a+BitVec.ofNat 64 i) ∧
      canonical (a+BitVec.ofNat 64 i) = true ∧ g.readable (a+BitVec.ofNat 64 i) := by
  exact ⟨r,loan,fun i hi => ⟨span i hi,entry.readCanonical r loan _ (span i hi),entry.readGranted r loan _ (span i hi)⟩⟩

theorem write_grant_span {g : Grants} {s : Cpu} (entry : Entry g s) {r : Region} {a : Address} {n : Nat}
    (loan : r ∈ writeRegions s) (span : Span r a n) :
    ∃ r ∈ writeRegions s, ∀ i < n, r.Contains (a+BitVec.ofNat 64 i) ∧
      canonical (a+BitVec.ofNat 64 i) = true ∧ g.writable (a+BitVec.ofNat 64 i) := by
  have readable : r ∈ readRegions s := by
    simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at loan
    rcases loan with rfl | rfl <;> simp [readRegions]
  exact ⟨r,loan,fun i hi => ⟨span i hi,entry.readCanonical r readable _ (span i hi),entry.writeGranted r loan _ (span i hi)⟩⟩

theorem caller_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site)
    {read write : Option (Address × Nat)}
    (r : ∀ a n, read = some (a,n) → ∃ region ∈ readRegions s, Span region a n)
    (w : ∀ a n, write = some (a,n) → ∃ region ∈ writeRegions s, Span region a n) :
    Granted g s (.caller ⟨sitePC s.rip i,(instructionAt i).len,read,write⟩) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hit := code_span entry i j hj
    have grant := entry.textGranted (callerCode s) (by simp [codeRegions]) _ hit
    exact ⟨hit,grant.2,grant.1⟩
  · intro a n eq
    obtain ⟨region,loan,span⟩ := r a n eq
    exact read_grant_span entry loan span
  · intro a n eq
    obtain ⟨region,loan,span⟩ := w a n eq
    exact write_grant_span entry loan span

theorem marked_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) : Granted g s (marked s.rip i) :=
  caller_grant entry i (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem marked_list_grant {g : Grants} {s : Cpu} (entry : Entry g s) (sites : List Site) :
    AllGranted g s (sites.map (marked s.rip)) := by
  intro e seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  exact marked_grant entry i

theorem read_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) {a : Address} {n : Nat} {r : Region}
    (loan : r ∈ readRegions s) (span : Span r a n) :
    Granted g s (.caller ⟨sitePC s.rip i,(instructionAt i).len,some (a,n),none⟩) := by
  apply caller_grant entry i _ (fun _ _ h => by cases h)
  intro p width h
  cases h
  exact ⟨r,loan,span⟩

theorem write_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) {a : Address} {n : Nat} {r : Region}
    (loan : r ∈ writeRegions s) (span : Span r a n) :
    Granted g s (.caller ⟨sitePC s.rip i,(instructionAt i).len,none,some (a,n)⟩) := by
  apply caller_grant entry i (fun _ _ h => by cases h) _
  intro p width h
  cases h
  exact ⟨r,loan,span⟩

theorem copy_code_span {g : Grants} {s : Cpu} (entry : Entry g s) {off width : Nat}
    (fit : off+width ≤ Discv5.Copy.Image.x86_64.length) :
    Span (copyCode s) (copyTarget s.rip + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply offset_in (entry.textValid _ (by simp [codeRegions]))
  change off+i < 9
  change off+width ≤ 9 at fit
  omega

theorem copy_event_grant {g : Grants} {s : Cpu} (entry : Entry g s) {pc : Address} {width : Nat}
    {read : Option (Address × Nat)} {write : Option Address}
    (code : Span (copyCode s) pc width)
    (r : ∀ a n, read = some (a,n) → ∃ region ∈ readRegions s, Span region a n)
    (w : ∀ a, write = some a → ∃ region ∈ writeRegions s, region.Contains a) :
    Granted g s (.copy ⟨pc,width,read,write⟩) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hit := code j hj
    have grant := entry.textGranted (copyCode s) (by simp [codeRegions]) _ hit
    exact ⟨hit,grant.2,grant.1⟩
  · intro a n h
    obtain ⟨region,loan,span⟩ := r a n h
    exact read_grant_span entry loan span
  · intro a h
    obtain ⟨region,loan,hit⟩ := w a h
    have readable : region ∈ readRegions s := by
      simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at loan
      rcases loan with rfl | rfl <;> simp [readRegions]
    exact ⟨region,loan,hit,entry.readCanonical region readable a hit,entry.writeGranted region loan a hit⟩

theorem copy_grant {g : Grants} {s : Cpu} (entry : Entry g s) {src dst : Address} {n : Nat} {r w : Region}
    (read : r ∈ readRegions s) (write : w ∈ writeRegions s)
    (source : Span r src n) (dest : Span w dst n)
    (stk : Span (stack s) (stack s).base 8) :
    AllGranted g s ((Discv5.Copy.X86_64.callTrace (copyTarget s.rip) dst src (stack s).base n).map Event.copy) := by
  intro e seen
  obtain ⟨ev,member,rfl⟩ := List.mem_map.mp seen
  simp only [Discv5.Copy.X86_64.callTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (rfl | copies) | rfl | rfl | rfl
  · apply copy_event_grant entry (by simpa using copy_code_span entry (off:=0) (width:=3) (by decide))
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  · simp only [Discv5.Copy.X86_64.copyTrace,List.mem_map,List.mem_range] at copies
    obtain ⟨i,hi,rfl⟩ := copies
    apply copy_event_grant entry (by simpa using copy_code_span entry (off:=3) (width:=2) (by decide))
    · intro a width h
      cases h
      refine ⟨r,read,?_⟩
      intro j hj
      have z : j = 0 := by omega
      subst j
      simpa using source i hi
    · intro a h
      cases h
      exact ⟨w,write,dest i hi⟩
  · apply copy_event_grant entry (by simpa using copy_code_span entry (off:=3) (width:=2) (by decide))
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  · apply copy_event_grant entry (by simpa using copy_code_span entry (off:=5) (width:=3) (by decide))
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  · apply copy_event_grant entry (by simpa using copy_code_span entry (off:=8) (width:=1) (by decide)) _
      (fun _ h => by cases h)
    intro a width h
    cases h
    exact ⟨stack s,by simp [readRegions],stk⟩

theorem readwrite_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) {a : Address} {n : Nat} {r : Region}
    (read : r ∈ readRegions s) (write : r ∈ writeRegions s) (span : Span r a n) :
    Granted g s (.caller ⟨sitePC s.rip i,(instructionAt i).len,some (a,n),some (a,n)⟩) := by
  apply caller_grant entry i
  · intro p width h; cases h; exact ⟨r,read,span⟩
  · intro p width h; cases h; exact ⟨r,write,span⟩

end Discv5.EntrySet.X86_64
