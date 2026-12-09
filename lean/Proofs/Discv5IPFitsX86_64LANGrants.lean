import Proofs.Discv5IPFitsX86_64LimitsGrants
import Proofs.Discv5IPFitsX86_64CallLoans

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500


theorem child_stack_covered {initial s : Cpu} {site : CallSite} (cursor : Cursor initial site.site s) :
    ∀ p, (IPLAN.X86_64.stack (entered initial s site)).Contains p → (stack initial).Contains p := by
  intro p covered
  change (Region.mk (entered initial s site).regs.rsp 8).Contains p at covered
  rw [entry_stack cursor] at covered
  refine ⟨covered.1, ?_⟩
  have upper := covered.2
  change p.toNat < (stack initial).base.toNat + 8 at upper
  change p.toNat < (stack initial).base.toNat + 96
  omega

theorem call_event_grant {g : Grants} {initial : Cpu} (entry : Entry g initial) (site : CallSite) :
    Granted g initial ⟨sitePC initial.rip site.site, 5, none, some ((stack initial).base, 8)⟩ := by
  have code : CodeGrant g initial (sitePC initial.rip site.site) 5 := by
    cases site <;> exact caller_code_grant entry _
  refine ⟨code, ?_, ?_⟩
  · simp
  · intro addr width equal
    simp only [Option.some.injEq, Prod.mk.injEq] at equal
    obtain ⟨rfl, rfl⟩ := equal.symm
    apply write_grant entry
    intro j fit
    exact Discv5.Bucket.X86_64.offset_in (frame_valid entry) (by change j < 96; omega)

namespace LANCall

theorem event_grant {g : Grants} {initial child : Cpu} {e : IPLAN.X86_64.Observation}
    (childGrant : IPLAN.X86_64.Granted g.toGrants child e)
    (code : IPLAN.X86_64.code child = lanCode initial)
    (inputs : ∀ p, (IPLAN.X86_64.input child).Contains p →
      (candidateLoan initial).Contains p ∨ (tableLoan initial).Contains p)
    (stack : ∀ p, (IPLAN.X86_64.stack child).Contains p → (stack initial).Contains p) :
    Granted g initial (event e) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · right; left
    intro i hi
    exact code ▸ (childGrant.2.1 i hi).1
  · intro i hi
    exact (childGrant.2.1 i hi).2
  · intro p width seen
    refine ⟨?_, ?_⟩
    · intro i hi
      have member := (childGrant.2.2 p width seen i hi).1
      rcases member with input | saved
      · rcases inputs _ input with candidate | table
        · exact Or.inr (Or.inl candidate)
        · exact Or.inr (Or.inr (Or.inr (Or.inl table)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (stack _ saved)))))
    · intro i hi
      exact (childGrant.2.2 p width seen i hi).2
  · simp [event]

theorem mapped_grants {g : Grants} {initial child : Cpu} {trace : List IPLAN.X86_64.Observation}
    (allow : ∀ e ∈ trace, IPLAN.X86_64.Granted g.toGrants child e)
    (code : IPLAN.X86_64.code child = lanCode initial)
    (inputs : ∀ p, (IPLAN.X86_64.input child).Contains p →
      (candidateLoan initial).Contains p ∨ (tableLoan initial).Contains p)
    (stack : ∀ p, (IPLAN.X86_64.stack child).Contains p → (stack initial).Contains p) :
    ∀ observed ∈ trace.map event, Granted g initial observed := by
  intro observed member
  obtain ⟨e, seen, rfl⟩ := List.mem_map.mp member
  exact event_grant (allow e seen) code inputs stack


theorem run_granted {g : Grants} {initial first : Cpu} (callee : Checked)
    (entry : Entry g initial) (here : first.rip = lanTarget initial.rip)
    (childEntry : IPLAN.X86_64.Entry g.toGrants first)
    (inputs : ∀ p, (IPLAN.X86_64.input first).Contains p →
      (candidateLoan initial).Contains p ∨ (tableLoan initial).Contains p)
    (stackCovered : ∀ p, (IPLAN.X86_64.stack first).Contains p → (stack initial).Contains p) :
    ∃ final trace, Replay initial.rip (returnPC initial) first trace final ∧
      trace.length ≤ 32 ∧ final.mem = first.mem ∧ final.ms = none ∧
      final.rip = IPLAN.X86_64.continuation first ∧ final.regs.rsp = first.regs.rsp + 8 ∧
      IPLAN.X86_64.kept final = IPLAN.X86_64.kept first ∧
      final.regs.rax = IPLAN.reference (IPLAN.X86_64.inputFamily first) (IPLAN.X86_64.inputAddress first) ∧
      ∀ e ∈ trace, Granted g initial e := by
  obtain ⟨final, trace, completed, bound, _, _⟩ := callee.termination g.toGrants first childEntry
  have readout := callee.reference g.toGrants first final trace childEntry completed
  obtain ⟨resume, sp, kept⟩ := callee.abi g.toGrants first final trace childEntry completed
  obtain ⟨grants, mem⟩ := callee.memorySafety g.toGrants first final trace childEntry completed
  have fetched := completed.1
  rw [here] at fetched
  have loaded := childEntry.loaded
  rw [here] at loaded
  have code : IPLAN.X86_64.code first = lanCode initial := by
    unfold IPLAN.X86_64.code lanCode
    rw [here]
  have inside (e : IPLAN.X86_64.Observation) (seen : e ∈ trace) : (lanCode initial).Contains e.pc := by
    obtain ⟨site, pc, _⟩ := (grants e seen).1
    have fits : ∀ i : IPLAN.X86_64.Site, IPLAN.X86_64.offsets[i.val]! < 180 := by decide +kernel
    rw [pc, here]
    exact Discv5.Bucket.X86_64.offset_in (lan_valid entry) (fits site)
  exact ⟨final, trace.map event, replay entry fetched loaded inside, by simpa using bound,
    mem, completed.2.2, resume, sp, kept, readout, mapped_grants grants code inputs stackCovered⟩

end LANCall
end Discv5.IPFits.X86_64
