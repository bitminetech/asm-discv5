import Proofs.Discv5IPFitsX86_64LANGrants
import Requirements.Discv5PrefixEqualX86_64

namespace Discv5.IPFits.X86_64.PrefixCall
open X86 Discv5.Baseline
open Discv5.Model.PrefixEqual.X86_64 (DataRead dataRead dataReads retire)
set_option maxRecDepth 6500

def readAccess : DataRead → Val × Nat
  | .inputByte p => (p, 1)
  | .returnWord p => (p, 8)

theorem observation_shape (s : Cpu) (site : Fin 24) :
    observe s (Discv5.Model.PrefixEqual.X86_64.instructionAt site) =
      ⟨s.rip, (Discv5.Model.PrefixEqual.X86_64.instructionAt site).len,
        (dataRead s site).map readAccess, none⟩ := by
  obtain ⟨i, hi⟩ := site
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem observation_reads (s : Cpu) (sites : List (Fin 24)) :
    (observations s sites).filterMap Access.read = (dataReads s sites).map readAccess := by
  induction sites generalizing s with
  | nil => rfl
  | cons site sites ih =>
    simp only [observations, dataReads, List.filterMap_cons, observation_shape, List.map_append, ih]
    cases dataRead s site <;> simp

theorem observation_writes (s : Cpu) (sites : List (Fin 24)) :
    ∀ e ∈ observations s sites, e.write = none := by
  induction sites generalizing s with
  | nil => simp [observations]
  | cons site sites ih =>
    intro e member
    simp only [observations, List.mem_cons] at member
    rcases member with rfl | later
    · rw [observation_shape]
    · exact ih _ e later


theorem data_grant {g : Grants} {initial child : Cpu} {read : DataRead}
    (allowed : Discv5.Requirements.PrefixEqual.X86_64.ReadAllowed (prefixAuthority g) child read)
    (left : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.leftExtent child).Contains p → (tableLoan initial).Contains p)
    (right : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.rightExtent child).Contains p → (candidateLoan initial).Contains p)
    (saved : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.stackExtent child).Contains p → (stack initial).Contains p) :
    ReadGrant g initial (readAccess read).1 (readAccess read).2 := by
  cases read with
  | inputByte p =>
    change (Discv5.Requirements.PrefixEqual.X86_64.DataAuthorized child p ∧ g.readable p ∧ canonical p = true) at allowed
    refine ⟨?_, ?_⟩
    · intro i hi
      have zero : i = 0 := by change i < 1 at hi; omega
      subst i
      simp only [BitVec.add_zero]
      rcases allowed.1 with l | r
      · exact Or.inr (Or.inr (Or.inr (Or.inl (left p l))))
      · exact Or.inr (Or.inl (right p r))
    · intro i hi
      have zero : i = 0 := by change i < 1 at hi; omega
      subst i
      simpa using ⟨allowed.2.2, allowed.2.1⟩
  | returnWord p =>
    change p = Discv5.Requirements.PrefixEqual.X86_64.stack child ∧
      (∀ i < 8, (Discv5.Requirements.PrefixEqual.X86_64.stackExtent child).Contains (p + BitVec.ofNat 64 i) ∧
        g.readable (p + BitVec.ofNat 64 i) ∧ canonical (p + BitVec.ofNat 64 i) = true) at allowed
    refine ⟨?_, ?_⟩
    · intro i hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (saved _ (allowed.2 i hi).1)))))
    · intro i hi
      exact ⟨(allowed.2 i hi).2.2, (allowed.2 i hi).2.1⟩


theorem observation_codes {g : Grants} {initial child current final : Cpu} {sites : List (Fin 24)}
    (native : Discv5.Model.PrefixEqual.X86_64.Replay child.rip current sites final)
    (code : Discv5.Requirements.PrefixEqual.X86_64.codeExtent child = prefixCode initial)
    (allowed : ∀ site ∈ sites, ∀ i < (Discv5.Model.PrefixEqual.X86_64.instructionAt site).len,
      (Discv5.Requirements.PrefixEqual.X86_64.codeExtent child).Contains
        (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) ∧
      g.executable (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) ∧
      canonical (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) = true) :
    ∀ e ∈ observations current sites, CodeGrant g initial e.pc e.width := by
  induction native with
  | done => simp [observations]
  | @next current final tail site here running fetched rest ih =>
    intro e member
    simp only [observations, List.mem_cons] at member
    rcases member with rfl | later
    · rw [observation_shape]
      simp only
      rw [here]
      refine ⟨Or.inr (Or.inr ?_), ?_⟩
      · intro i hi
        exact code ▸ (allowed site (by simp) i hi).1
      · intro i hi
        have grant := allowed site (by simp) i hi
        exact ⟨grant.2.2, grant.2.1⟩
    · exact ih (fun x hx => allowed x (List.mem_cons_of_mem _ hx)) e later

theorem all_granted {g : Grants} {initial child final : Cpu} {sites : List (Fin 24)}
    (native : Discv5.Model.PrefixEqual.X86_64.Replay child.rip child sites final)
    (code : Discv5.Requirements.PrefixEqual.X86_64.codeExtent child = prefixCode initial)
    (allowed : ∀ site ∈ sites, ∀ i < (Discv5.Model.PrefixEqual.X86_64.instructionAt site).len,
      (Discv5.Requirements.PrefixEqual.X86_64.codeExtent child).Contains
        (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) ∧
      g.executable (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) ∧
      canonical (Discv5.Model.PrefixEqual.X86_64.sitePC child.rip site + BitVec.ofNat 64 i) = true)
    (reads : ∀ read ∈ dataReads child sites,
      Discv5.Requirements.PrefixEqual.X86_64.ReadAllowed (prefixAuthority g) child read)
    (left : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.leftExtent child).Contains p → (tableLoan initial).Contains p)
    (right : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.rightExtent child).Contains p → (candidateLoan initial).Contains p)
    (saved : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.stackExtent child).Contains p → (stack initial).Contains p) :
    ∀ e ∈ observations child sites, Granted g initial e := by
  intro e seen
  refine ⟨observation_codes native code allowed e seen, ?_, ?_⟩
  · intro p width found
    have present : (p, width) ∈ (dataReads child sites).map readAccess := by
      rw [← observation_reads]
      exact List.mem_filterMap.mpr ⟨e, seen, found⟩
    obtain ⟨read, listed, same⟩ := List.mem_map.mp present
    have permit := data_grant (reads read listed) left right saved
    cases pair : readAccess read with
    | mk a n =>
      simp only [pair, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simpa only [pair] using permit
  · intro p width found
    rw [observation_writes child sites e seen] at found
    contradiction


theorem run_granted {g : Grants} {initial first : Cpu} (callee : Checked)
    (entry : Entry g initial) (here : first.rip = prefixTarget initial.rip)
    (childEntry : Discv5.Requirements.PrefixEqual.X86_64.Entry (prefixAuthority g) first)
    (code : Discv5.Requirements.PrefixEqual.X86_64.codeExtent first = prefixCode initial)
    (left : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.leftExtent first).Contains p → (tableLoan initial).Contains p)
    (right : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.rightExtent first).Contains p → (candidateLoan initial).Contains p)
    (saved : ∀ p, (Discv5.Requirements.PrefixEqual.X86_64.stackExtent first).Contains p → (stack initial).Contains p) :
    ∃ final sites, Replay initial.rip (returnPC initial) first (observations first sites) final ∧
      sites.length = Discv5.Requirements.PrefixEqual.X86_64.retirementBudget first ∧
      final.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult first ∧
      final.mem = first.mem ∧ final.ms = none ∧
      final.rip = Discv5.Requirements.PrefixEqual.X86_64.returnPC first ∧
      final.regs.rsp = first.regs.rsp + 8#64 ∧
      Discv5.Requirements.PrefixEqual.X86_64.SavedRegisters first final ∧
      Discv5.Requirements.PrefixEqual.X86_64.StableMachineState first final ∧
      ∀ e ∈ observations first sites, Granted g initial e := by
  obtain ⟨⟨final, sites, completed, count⟩, _⟩ := callee.termination (prefixAuthority g) first childEntry
  obtain ⟨resume, sp, registers, machine⟩ := callee.abi (prefixAuthority g) first final sites childEntry completed
  obtain ⟨keepMem, safe⟩ := callee.memorySafety (prefixAuthority g) first childEntry
  obtain ⟨mem, live⟩ := keepMem final sites completed.1
  obtain ⟨_, reads, codeGrants⟩ := safe final sites completed
  have parent : Replay initial.rip (returnPC initial) first (observations first sites) final := by
    have child := completed.1
    rw [here] at child
    exact replay entry child
  exact ⟨final, sites, parent, count, callee.reference (prefixAuthority g) first final sites childEntry completed,
    mem, live, resume, sp, registers, machine, all_granted completed.1 code codeGrants reads left right saved⟩

end Discv5.IPFits.X86_64.PrefixCall
