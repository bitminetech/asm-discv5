import Proofs.Discv5IPFitsX86_64Placement
import Requirements.Discv5PrefixEqualX86_64
import Proofs.Discv5IPLANX86_64Memory

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

namespace LANCall

def event (e : IPLAN.X86_64.Observation) : Access := ⟨e.pc, e.width, e.read, none⟩

private theorem caller_observation (current : Cpu) (instruction : Instr)
    (member : instruction ∈ IPLAN.X86_64.instructions) :
    observe current instruction = event (IPLAN.X86_64.observe current instruction) := by
  simp only [IPLAN.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals rfl

theorem replay {g : Grants} {initial first final : Cpu} {stop : Val} {trace : List IPLAN.X86_64.Observation}
    (entry : Entry g initial) (native : IPLAN.X86_64.Replay (lanTarget initial.rip) stop first trace final)
    (images : IPLAN.X86_64.ImageLoaded (lanTarget initial.rip) first.mem)
    (footprint : ∀ e ∈ trace, (lanCode initial).Contains e.pc) :
    Replay initial.rip (returnPC initial) first (trace.map event) final := by
  induction native with
  | done => exact .done _
  | @next current final instruction tail live inside fetched rest ih =>
    have lan : (lanCode initial).Contains current.rip :=
      footprint (IPLAN.X86_64.observe current instruction) (by simp)
    have opcode := IPLAN.X86_64.fetch_member images fetched
    have memEq := (IPLAN.X86_64.instructions_readOnly opcode).memEffect (s := current)
    have lifted := fetch_lan entry.codeValid (lan_outside_caller entry _ lan) fetched
    have before : current.rip ≠ returnPC initial := by
      intro done
      exact entry.returnOutside _ (by simp [codeLoans]) (done ▸ lan)
    simp only [List.map_cons, ← caller_observation current instruction opcode]
    exact .next live before lifted
      (ih (memEq.symm ▸ images) (fun e h => footprint e (List.mem_cons_of_mem _ h)))

abbrev Checked := Equal IPLAN.X86_64.requirements

theorem run {g : Grants} {initial first : Cpu} (callee : Checked)
    (entry : Entry g initial) (here : first.rip = lanTarget initial.rip)
    (childEntry : IPLAN.X86_64.Entry g.toGrants first) :
    ∃ final trace, Replay initial.rip (returnPC initial) first trace final ∧
      trace.length ≤ 32 ∧ final.mem = first.mem ∧ final.ms = none ∧
      final.rip = IPLAN.X86_64.continuation first ∧ final.regs.rsp = first.regs.rsp + 8 ∧
      IPLAN.X86_64.kept final = IPLAN.X86_64.kept first ∧
      final.regs.rax = IPLAN.reference (IPLAN.X86_64.inputFamily first) (IPLAN.X86_64.inputAddress first) := by
  obtain ⟨final, trace, completed, bound, _, _⟩ := callee.termination g.toGrants first childEntry
  have readout := callee.reference g.toGrants first final trace childEntry completed
  obtain ⟨resume, sp, kept⟩ := callee.abi g.toGrants first final trace childEntry completed
  obtain ⟨grants, mem⟩ := callee.memorySafety g.toGrants first final trace childEntry completed
  have fetched := completed.1
  rw [here] at fetched
  have loaded := childEntry.loaded
  rw [here] at loaded
  have inside (e : IPLAN.X86_64.Observation) (seen : e ∈ trace) : (lanCode initial).Contains e.pc := by
    obtain ⟨site, pc, _⟩ := (grants e seen).1
    have fits : ∀ i : IPLAN.X86_64.Site, IPLAN.X86_64.offsets[i.val]! < 180 := by decide +kernel
    rw [pc, here]
    exact offset_in (lan_valid entry) (fits site)
  exact ⟨final, trace.map event, replay entry fetched loaded inside, by simpa using bound,
    mem, completed.2.2, resume, sp, kept, readout⟩

end LANCall

namespace PrefixCall

open Discv5.Model.PrefixEqual.X86_64 in
def observations (s : Cpu) : List (Fin 24) → List Access
  | [] => []
  | site :: sites => observe s (Discv5.Model.PrefixEqual.X86_64.instructionAt site) :: observations (retire site s) sites

theorem replay {g : Grants} {initial first final : Cpu} {sites : List (Fin 24)}
    (entry : Entry g initial)
    (native : Discv5.Model.PrefixEqual.X86_64.Replay (prefixTarget initial.rip) first sites final) :
    Replay initial.rip (returnPC initial) first (observations first sites) final := by
  induction native with
  | done => exact .done _
  | @next current final tail site here running fetched _ ih =>
    have fits : ∀ i : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[i.val]! < 70 := by decide +kernel
    have inPrefix : (prefixCode initial).Contains current.rip := by
      rw [here]
      exact offset_in (prefix_valid entry) (fits site)
    have valid := fetch_prefix entry.codeValid (lan_valid entry)
      (prefix_outside_caller entry _ inPrefix) (prefix_outside_lan entry _ inPrefix) fetched
    have before : current.rip ≠ returnPC initial := by
      intro eq
      exact entry.returnOutside _ (by simp [codeLoans]) (eq ▸ inPrefix)
    exact .next running before valid ih

abbrev Checked := Discv5.Requirements.PrefixEqual.X86_64.Expected

theorem run {g : Grants} {authority : Discv5.Requirements.PrefixEqual.X86_64.Authority}
    {initial first : Cpu} (callee : Checked) (entry : Entry g initial)
    (here : first.rip = prefixTarget initial.rip)
    (childEntry : Discv5.Requirements.PrefixEqual.X86_64.Entry authority first) :
    ∃ final sites, Replay initial.rip (returnPC initial) first (observations first sites) final ∧
      sites.length = Discv5.Requirements.PrefixEqual.X86_64.retirementBudget first ∧
      final.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult first ∧
      final.mem = first.mem ∧ final.ms = none ∧
      final.rip = Discv5.Requirements.PrefixEqual.X86_64.returnPC first ∧
      final.regs.rsp = first.regs.rsp + 8#64 ∧
      Discv5.Requirements.PrefixEqual.X86_64.SavedRegisters first final ∧
      Discv5.Requirements.PrefixEqual.X86_64.StableMachineState first final := by
  obtain ⟨⟨final, sites, completed, count⟩, _⟩ := callee.termination authority first childEntry
  obtain ⟨resume, sp, registers, machine⟩ := callee.abi authority first final sites childEntry completed
  obtain ⟨keepMem, _⟩ := callee.memorySafety authority first childEntry
  obtain ⟨mem, live⟩ := keepMem final sites completed.1
  have child := completed.1
  rw [here] at child
  exact ⟨final, sites, replay entry child, count, callee.reference authority first final sites childEntry completed,
    mem, live, resume, sp, registers, machine⟩

end PrefixCall

end Discv5.IPFits.X86_64
