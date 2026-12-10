import Proofs.Discv5ShellCloseARM64MacOSEffects

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC)
open Discv5.ShellSockaddr.ARM64 (Within Span)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem selfSpan (a : Address) (n : Nat) : Span a n a n :=
  fun i hi => ⟨i, hi, rfl⟩

theorem siteSpan (a : Address) {i width : Nat} (fits : 4*i+4 ≤ width) :
    Span a width (sitePC a i) 4 := by
  intro j small
  exact ⟨4*i+j, by omega, by unfold sitePC; rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem stackSpan (s : State) {off n : Nat} (fits : off+n ≤ 80) :
    Span (frame s).base 80 ((frame s).base + BitVec.ofNat 64 off) n :=
  fun i small => inside_frame fits ⟨i, small, rfl⟩

private theorem stackSaveRead {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (off : Nat) (fits : off + 16 ≤ 64) :
    (∃ r ∈ readRegions s, Span r.base r.size (saveBase s + BitVec.ofNat 64 off) 16) ∧
    s.mem.canRead (saveBase s + BitVec.ofNat 64 off) 16 = true := by
  rw [restore_offset]
  exact ⟨⟨frame s, by simp [readRegions], stackSpan s (by omega)⟩,
    stackReadable entry (fun _ _ h => h) (by omega)⟩

private theorem stackSaveWrite {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (off : Nat) (fits : off + 16 ≤ 64) :
    (∃ r ∈ writeRegions s, Span r.base r.size (saveBase s + BitVec.ofNat 64 off) 16) ∧
    s.mem.canWrite (saveBase s + BitVec.ofNat 64 off) 16 = true := by
  rw [restore_offset]
  exact ⟨⟨frame s, by simp [writeRegions], stackSpan s (by omega)⟩,
    stackWritable entry (fun _ => rfl) (by omega)⟩

private theorem plainEvent {s : State} (a : Address) (n i : Nat) (instrs : List Instr)
    (code : Region.mk a n ∈ codeRegions s.pc) (fits : 4*i+4 ≤ n) :
    Granted s (eventAt a instrs i) := by
  refine ⟨fun _ => ⟨⟨a,n⟩, code, siteSpan a fits⟩, ?_, ?_⟩ <;> simp [eventAt]

private theorem readingEvent {s : State} (a : Address) (n i : Nat) (instrs : List Instr)
    (code : Region.mk a n ∈ codeRegions s.pc) (fits : 4*i+4 ≤ n) (p : Address) (w : Nat)
    (reads : (∃ r ∈ readRegions s, Span r.base r.size p w) ∧ s.mem.canRead p w = true) :
    Granted s (eventAt a instrs i [(p,w)]) := by
  refine ⟨fun _ => ⟨⟨a,n⟩, code, siteSpan a fits⟩, ?_, ?_⟩
  · intro whereAt width h
    simp only [eventAt, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact reads
  · simp [eventAt]

private theorem writingEvent {s : State} (a : Address) (n i : Nat) (instrs : List Instr)
    (code : Region.mk a n ∈ codeRegions s.pc) (fits : 4*i+4 ≤ n) (p : Address) (w : Nat)
    (writes : (∃ r ∈ writeRegions s, Span r.base r.size p w) ∧ s.mem.canWrite p w = true) :
    Granted s (eventAt a instrs i [] [(p,w)]) := by
  refine ⟨fun _ => ⟨⟨a,n⟩, code, siteSpan a fits⟩, ?_, ?_⟩
  · simp [eventAt]
  · intro whereAt width h
    simp only [eventAt, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact writes

private theorem mainRead {s : State} (i : Nat) (fits : i < 18) (p : Address) (w : Nat)
    (reads : (∃ r ∈ readRegions s, Span r.base r.size p w) ∧ s.mem.canRead p w = true) :
    Granted s (mainEvent s.pc i [(p,w)]) :=
  readingEvent _ 72 _ _ (by simp [codeRegions]) (by omega) _ _ reads

private theorem mainWrite {s : State} (i : Nat) (fits : i < 18) (p : Address) (w : Nat)
    (writes : (∃ r ∈ writeRegions s, Span r.base r.size p w) ∧ s.mem.canWrite p w = true) :
    Granted s (mainEvent s.pc i [] [(p,w)]) :=
  writingEvent _ 72 _ _ (by simp [codeRegions]) (by omega) _ _ writes

private theorem mainPlain {s : State} (i : Nat) (fits : i < 18) :
    Granted s (mainEvent s.pc i) :=
  plainEvent _ 72 _ _ (by simp [codeRegions]) (by omega)

private theorem prologue_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s)
    (e : Observation) (h : e ∈ publicPrologue s.pc s.sp) : Granted s e := by
  simp only [publicPrologue, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · apply mainWrite 0 (by decide)
    simpa only [BitVec.add_zero] using stackSaveWrite entry 0 (by decide)
  · exact mainPlain 1 (by decide)
  · apply mainWrite 2 (by decide)
    exact stackSaveWrite entry 16 (by decide)
  · apply mainWrite 3 (by decide)
    exact stackSaveWrite entry 32 (by decide)
  · apply mainWrite 4 (by decide)
    exact stackSaveWrite entry 48 (by decide)

private theorem branch_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s)
    (e : Observation) (h : e ∈ publicBranch s.pc (context s)) : Granted s e := by
  simp only [publicBranch, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact mainPlain 5 (by decide)
  · exact mainRead 6 (by decide) _ _ ⟨⟨⟨context s, 8⟩, by simp [readRegions], selfSpan _ _⟩, entry.socketRead⟩
  · exact mainPlain 7 (by decide)
  · exact mainPlain 8 (by decide)

private theorem stub_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s)
    (e : Observation) (h : e ∈ publicStub s.pc) : Granted s e := by
  simp only [publicStub, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact plainEvent _ 12 _ _ (by simp [codeRegions]) (by decide)
  · apply readingEvent _ 12 _ _ (by simp [codeRegions]) (by decide)
    exact ⟨⟨⟨lazySlot s.pc,8⟩, by simp [readRegions, loaderData], selfSpan _ _⟩, entry.slotRead⟩
  · exact plainEvent _ 12 _ _ (by simp [codeRegions]) (by decide)

private theorem binder_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (mode : loader.binding = .unresolved)
    (e : Observation) (h : e ∈ publicBinder s.pc s.sp loader.binderAPI) : Granted s e := by
  simp only [publicBinder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply readingEvent _ 8 _ _ (by simp [codeRegions]) (by decide)
    exact ⟨⟨⟨helperPC s.pc + 8,4⟩, by simp [readRegions, loaderData], selfSpan _ _⟩, entry.indexRead⟩
  · exact plainEvent _ 8 _ _ (by simp [codeRegions]) (by decide)
  · exact plainEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
  · exact plainEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
  · apply writingEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
    exact ⟨⟨frame s, by simp [writeRegions], fun i small => ⟨i, by change i < 80; omega, rfl⟩⟩,
      by simpa only [BitVec.add_zero] using stackWritable entry (fun _ => rfl) (off := 0) (width := 16) (by decide)⟩
  · exact plainEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
  · apply readingEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
    exact ⟨⟨⟨binderSlot s.pc,8⟩, by simp [readRegions, loaderData], selfSpan _ _⟩, entry.binderRead⟩
  · exact plainEvent _ 24 _ _ (by simp [codeRegions]) (by decide)
  · refine ⟨by intro h; contradiction, ?_, ?_⟩
    · intro a width h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨frame s, by simp [readRegions], fun i small => ⟨i, by change i < 80; omega, rfl⟩⟩,
        by simpa only [BitVec.add_zero] using stackReadable entry (fun _ _ h => h) (off := 0) (width := 16) (by decide)⟩
    · intro a width h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨⟨lazySlot s.pc,8⟩, by simp [writeRegions], selfSpan _ _⟩, entry.slotWritable mode⟩

private theorem leave_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s)
    (e : Observation) (h : e ∈ publicReturn s.pc s.sp) : Granted s e := by
  simp only [publicReturn, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mainPlain 12 (by decide)
  · apply mainRead 13 (by decide)
    exact stackSaveRead entry 48 (by decide)
  · apply mainRead 14 (by decide)
    exact stackSaveRead entry 32 (by decide)
  · apply mainRead 15 (by decide)
    exact stackSaveRead entry 16 (by decide)
  · apply mainRead 16 (by decide)
    simpa only [BitVec.add_zero] using stackSaveRead entry 0 (by decide)
  · exact mainPlain 17 (by decide)

private theorem path_grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {s : State}
    (entry : Entry loader owned table s) (e : Observation)
    (h : e ∈ publicPath s.pc s.sp (context s) (found s) loader) : Granted s e := by
  unfold publicPath at h
  split at h
  · exact False.elim (List.not_mem_nil h)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | stub) | binder) | (rfl | rfl | rfl)
    · exact mainPlain 9 (by decide)
    · exact stub_grants entry e stub
    · cases mode : loader.binding
      · exact binder_grants entry mode e (by simpa only [mode] using binder)
      · exact False.elim (List.not_mem_nil (by simpa only [mode] using binder))
    · exact ⟨by intro impossible; contradiction, by simp, by simp⟩
    · exact mainPlain 10 (by decide)
    · exact mainWrite 11 (by decide) _ _ ⟨⟨⟨context s, 8⟩, by simp [writeRegions], selfSpan _ _⟩, entry.socketWrite⟩

theorem grants {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion)
    (e : Observation) (h : e ∈ trace loader regs c s) : Granted s e := by
  rw [trace_public entry] at h
  simp only [publicTrace, List.mem_append] at h
  rcases h with ((before | branch) | path) | after
  · exact prologue_grants entry e before
  · exact branch_grants entry e branch
  · exact path_grants entry e path
  · exact leave_grants entry e after

end Discv5.ShellClose.ARM64.MacOS
