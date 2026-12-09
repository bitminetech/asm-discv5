import Proofs.Discv5IPFitsX86_64Public

namespace Discv5.IPFits.X86_64.LANCall

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem lift_completed {g : Grants} {initial first final : Cpu} {trace : List IPLAN.X86_64.Observation}
    (callee : Checked) (entry : Entry g initial) (here : first.rip = lanTarget initial.rip)
    (childEntry : IPLAN.X86_64.Entry g.toGrants first) (childRun : IPLAN.X86_64.Completed first final trace) :
    Replay initial.rip (returnPC initial) first (trace.map event) final := by
  obtain ⟨grants, _⟩ := callee.memorySafety g.toGrants first final trace childEntry childRun
  have fetched := childRun.1
  rw [here] at fetched
  have loaded := childEntry.loaded
  rw [here] at loaded
  have inside (e : IPLAN.X86_64.Observation) (seen : e ∈ trace) : (lanCode initial).Contains e.pc := by
    obtain ⟨site, pc, _⟩ := (grants e seen).1
    have fits : ∀ i : IPLAN.X86_64.Site, IPLAN.X86_64.offsets[i.val]! < 180 := by decide +kernel
    rw [pc, here]
    exact offset_in (lan_valid entry) (fits site)
  exact replay entry fetched loaded inside

theorem paired_runs {ga gb : Grants} {a b firstA firstB : Cpu} (callee : Checked)
    (ea : Entry ga a) (eb : Entry gb b)
    (hereA : firstA.rip = lanTarget a.rip) (hereB : firstB.rip = lanTarget b.rip)
    (childA : IPLAN.X86_64.Entry ga.toGrants firstA) (childB : IPLAN.X86_64.Entry gb.toGrants firstB)
    (same : IPLAN.X86_64.PublicEq firstA firstB) :
    ∃ finalA finalB trace,
      Replay a.rip (returnPC a) firstA trace finalA ∧
      Replay b.rip (returnPC b) firstB trace finalB ∧
      finalA.mem = firstA.mem ∧ finalB.mem = firstB.mem ∧
      finalA.ms = none ∧ finalB.ms = none ∧
      finalA.rip = IPLAN.X86_64.continuation firstA ∧ finalB.rip = IPLAN.X86_64.continuation firstB ∧
      finalA.regs.rsp = firstA.regs.rsp + 8 ∧ finalB.regs.rsp = firstB.regs.rsp + 8 ∧
      IPLAN.X86_64.kept finalA = IPLAN.X86_64.kept firstA ∧
      IPLAN.X86_64.kept finalB = IPLAN.X86_64.kept firstB ∧
      finalA.regs.rax = IPLAN.reference (IPLAN.X86_64.inputFamily firstA) (IPLAN.X86_64.inputAddress firstA) ∧
      finalB.regs.rax = IPLAN.reference (IPLAN.X86_64.inputFamily firstB) (IPLAN.X86_64.inputAddress firstB) := by
  obtain ⟨finalA, traceA, runA, _, _, _⟩ := callee.termination ga.toGrants firstA childA
  obtain ⟨finalB, traceB, runB, _, _, _⟩ := callee.termination gb.toGrants firstB childB
  have traces := (callee.publicTrace ga.toGrants gb.toGrants firstA firstB finalA finalB traceA traceB
    childA childB same runA runB).1
  obtain ⟨pcA, spA, keepA⟩ := callee.abi ga.toGrants firstA finalA traceA childA runA
  obtain ⟨pcB, spB, keepB⟩ := callee.abi gb.toGrants firstB finalB traceB childB runB
  have memA := (callee.memorySafety ga.toGrants firstA finalA traceA childA runA).2
  have memB := (callee.memorySafety gb.toGrants firstB finalB traceB childB runB).2
  refine ⟨finalA, finalB, traceA.map event, lift_completed callee ea hereA childA runA, ?_,
    memA, memB, runA.2.2, runB.2.2, pcA, pcB, spA, spB, keepA, keepB,
    callee.reference ga.toGrants firstA finalA traceA childA runA,
    callee.reference gb.toGrants firstB finalB traceB childB runB⟩
  rw [traces]
  exact lift_completed callee eb hereB childB runB

end Discv5.IPFits.X86_64.LANCall

namespace Discv5.IPFits.X86_64.PrefixCall
open X86
open Discv5.Model.PrefixEqual.X86_64 (dataRead dataReads retire)
set_option maxRecDepth 6500

theorem read_presence (a b : Cpu) (site : Fin 24) :
    (dataRead a site).isSome = (dataRead b site).isSome := by
  obtain ⟨i, hi⟩ := site
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observations_equal {base : Val} {a b fa fb : Cpu} {sites : List (Fin 24)}
    (left : Discv5.Model.PrefixEqual.X86_64.Replay base a sites fa)
    (right : Discv5.Model.PrefixEqual.X86_64.Replay base b sites fb)
    (reads : dataReads a sites = dataReads b sites) : observations a sites = observations b sites := by
  induction left generalizing b fb with
  | done => rfl
  | @next current final tail site here live fetched rest ih =>
    cases right with
    | next _ hereB _ _ restB =>
      have presence := read_presence current b site
      cases readA : dataRead current site with
      | none =>
        cases readB : dataRead b site with
        | some x => simp [readA, readB] at presence
        | none =>
          have tails : dataReads (retire site current) tail = dataReads (retire site b) tail := by
            simpa only [dataReads, readA, readB, Option.toList_none, List.nil_append] using reads
          simp only [observations, observation_shape, readA, readB, Option.map_none, here, hereB,
            ih restB tails]
      | some x =>
        cases readB : dataRead b site with
        | none => simp [readA, readB] at presence
        | some y =>
          have h : x = y ∧ dataReads (retire site current) tail = dataReads (retire site b) tail := by
            simpa only [dataReads, readA, readB, Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] using reads
          simp only [observations, observation_shape, readA, readB, Option.map_some, here, hereB, h.1,
            ih restB h.2]
theorem paired_runs {ga gb : Grants} {authorityA authorityB : Discv5.Requirements.PrefixEqual.X86_64.Authority}
    {a b firstA firstB : Cpu} (callee : Checked)
    (ea : Entry ga a) (eb : Entry gb b)
    (hereA : firstA.rip = prefixTarget a.rip) (hereB : firstB.rip = prefixTarget b.rip)
    (childA : Discv5.Requirements.PrefixEqual.X86_64.Entry authorityA firstA)
    (childB : Discv5.Requirements.PrefixEqual.X86_64.Entry authorityB firstB)
    (same : Discv5.Requirements.PrefixEqual.X86_64.PublicEq firstA firstB) :
    ∃ finalA finalB trace,
      Replay a.rip (returnPC a) firstA trace finalA ∧
      Replay b.rip (returnPC b) firstB trace finalB ∧
      finalA.mem = firstA.mem ∧ finalB.mem = firstB.mem ∧
      finalA.ms = none ∧ finalB.ms = none ∧
      finalA.rip = Discv5.Requirements.PrefixEqual.X86_64.returnPC firstA ∧
      finalB.rip = Discv5.Requirements.PrefixEqual.X86_64.returnPC firstB ∧
      finalA.regs.rsp = firstA.regs.rsp + 8#64 ∧ finalB.regs.rsp = firstB.regs.rsp + 8#64 ∧
      Discv5.Requirements.PrefixEqual.X86_64.SavedRegisters firstA finalA ∧
      Discv5.Requirements.PrefixEqual.X86_64.SavedRegisters firstB finalB ∧
      Discv5.Requirements.PrefixEqual.X86_64.StableMachineState firstA finalA ∧
      Discv5.Requirements.PrefixEqual.X86_64.StableMachineState firstB finalB ∧
      finalA.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult firstA ∧
      finalB.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult firstB := by
  obtain ⟨⟨finalA, sitesA, runA, _⟩, _⟩ := callee.termination authorityA firstA childA
  obtain ⟨⟨finalB, sitesB, runB, _⟩, _⟩ := callee.termination authorityB firstB childB
  obtain ⟨sitesEq, readsEq⟩ := callee.publicTrace authorityA authorityB firstA firstB finalA finalB sitesA sitesB
    childA childB same runA runB
  subst sitesB
  have left := runA.1
  have right := runB.1
  have rightCommon := right
  rw [← same.1] at rightCommon
  have eventEq := observations_equal left rightCommon readsEq
  have liftedA := left
  rw [hereA] at liftedA
  have liftedB := right
  rw [hereB] at liftedB
  obtain ⟨pcA, spA, keepA, stableA⟩ := callee.abi authorityA firstA finalA sitesA childA runA
  obtain ⟨pcB, spB, keepB, stableB⟩ := callee.abi authorityB firstB finalB sitesA childB runB
  obtain ⟨memA, liveA⟩ := (callee.memorySafety authorityA firstA childA).1 finalA sitesA runA.1
  obtain ⟨memB, liveB⟩ := (callee.memorySafety authorityB firstB childB).1 finalB sitesA runB.1
  refine ⟨finalA, finalB, observations firstA sitesA, replay ea liftedA, ?_, memA, memB, liveA, liveB,
    pcA, pcB, spA, spB, keepA, keepB, stableA, stableB,
    callee.reference authorityA firstA finalA sitesA childA runA,
    callee.reference authorityB firstB finalB sitesA childB runB⟩
  rw [eventEq]
  exact replay eb liftedB

end Discv5.IPFits.X86_64.PrefixCall
