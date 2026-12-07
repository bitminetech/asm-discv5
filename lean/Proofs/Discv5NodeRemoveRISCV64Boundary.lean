import Requirements.Discv5NodeRemoveRISCV64
import Proofs.Discv5NodeRemoveRISCV64Whole

namespace Discv5.Requirements.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.NodeRemove.RISCV64
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)
open Discv5.Reference.NodeCount (Slot slotAddress slots slotSize)
open Discv5.Reference.NodeRemove (promoted scan scan_index qualifies)

set_option maxRecDepth 20000

private theorem encoding_eq {a b : Encoding} (same : fetchResult a = fetchResult b) : a = b := by
  cases a <;> cases b <;> simp [fetchResult] at same ⊢ <;> exact same

private theorem observations_match {base : Address} {s : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (address : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset)
    (encoding : a.encoding = b.encoding) (instructionEq : a.instr = b.instr) :
    observe base a s = observe base b s := by
  have scalar : a.scalar = b.scalar := by
    have leftShape := scalar_at ma
    have rightShape := scalar_at mb
    rw [encoding] at leftShape
    cases kind : b.encoding with
    | base =>
      rw [kind] at leftShape rightShape
      exact leftShape.symm.trans (instructionEq.trans rightShape)
    | compressed =>
      rw [kind] at leftShape rightShape
      rw [instructionEq, rightShape] at leftShape
      exact ExecutionResult.ExecuteAs.inj (Option.some.inj leftShape).symm
  simp only [observe, observationAt, address, encoding, scalar]

private theorem retire_matches {base : Address} {s leftAfter rightAfter : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (pcA : s.regs.get? .PC = some (base + BitVec.ofNat 64 a.offset))
    (pcB : s.regs.get? .PC = some (base + BitVec.ofNat 64 b.offset))
    (fetchA : (fetch ()).run s = .ok (fetchResult a.encoding) s)
    (fetchB : (fetch ()).run s = .ok (fetchResult b.encoding) s)
    (decodeA : a.encoding.decode.run s = .ok a.instr s)
    (decodeB : b.encoding.decode.run s = .ok b.instr s)
    (retireA : (retireDecoded a.encoding.width a.instr).run s = .ok true leftAfter)
    (retireB : (retireDecoded b.encoding.width b.instr).run s = .ok true rightAfter) :
    observe base a s = observe base b s ∧ leftAfter = rightAfter := by
  have enc := encoding_eq (EStateM.Result.ok.inj (fetchA.symm.trans fetchB)).1
  rw [enc] at decodeA
  have inst := (EStateM.Result.ok.inj (decodeA.symm.trans decodeB)).1
  rw [enc, inst] at retireA
  exact ⟨observations_match ma mb (Option.some.inj (pcA.symm.trans pcB)) enc inst,
    (EStateM.Result.ok.inj (retireA.symm.trans retireB)).2⟩

/-- Match arbitrary prefixes in the unfiltered Sail replay relation against the
constructed execution, including prefixes whose caller has not yet returned. -/
private theorem match_prefix {place : Placement} {table : Region} {base returnAddress : Address} {s final other : Machine}
    {canonicalSites otherSites : List Observation}
    (outside : ∀ site ∈ sites, returnAddress ≠ base + BitVec.ofNat 64 site.offset)
    (run : FramedReplay place table base s canonicalSites final) (returns : final.regs.get? .PC = some returnAddress)
    (execution : Replay base s otherSites other) :
    otherSites.length ≤ canonicalSites.length ∧ Stable place table s other ∧
      (other.regs.get? .PC = some returnAddress → canonicalSites = otherSites ∧ final = other) := by
  induction run generalizing other otherSites with
  | done s =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, ⟨Preserves.refl s, RAMFrame.refl _ _⟩, fun _ => ⟨rfl, rfl⟩⟩
    | next site member atPC =>
      exact False.elim (outside site member (Option.some.inj (returns.symm.trans atPC)))
  | @next s after final event tail first frame memory rest ih =>
    cases first with
    | next site member atPC fetched decoded retired unit =>
      cases unit
      cases execution with
      | done =>
        refine ⟨Nat.zero_le _, ⟨Preserves.refl s, RAMFrame.refl _ _⟩, fun returned => ?_⟩
        exact False.elim (outside site member (Option.some.inj (returned.symm.trans atPC)))
      | next alternative alternativeMember otherPC otherFetch otherDecode otherRetire otherRest =>
        obtain ⟨observation, state⟩ := retire_matches member alternativeMember atPC otherPC
          fetched otherFetch decoded otherDecode retired otherRetire
        obtain ⟨bound, protectedState, completed⟩ := ih returns (state.symm ▸ otherRest)
        refine ⟨Nat.succ_le_succ bound, ⟨frame.trans protectedState.1, memory.trans protectedState.2⟩, fun returned => ?_⟩
        obtain ⟨sameTrace, sameFinal⟩ := completed returned
        exact ⟨by rw [observation, sameTrace], sameFinal⟩


theorem post {place : Placement} {s final : Machine} {trace : List Observation}
    (entry : Entry place s) (execution : Completed s final trace) :
    trace = expectedTrace place s (nodeIndex place s) ∧
      final.mem = ((referenceWrites place s).foldl (applyStore place) s).mem ∧
      Stable place (tableRegion place s) s final := by
  obtain ⟨known, replay, returned, ref, _⟩ := run_call entry.call
  have witness := match_prefix entry.returnOutside replay returned execution.1
  obtain ⟨traceEq, finalEq⟩ := witness.2.2 execution.2
  exact ⟨traceEq.symm, finalEq ▸ ref, witness.2.1⟩

theorem prefix_info {place : Placement} {s reached : Machine} {trace : List Observation}
    (entry : Entry place s) (replay : Replay (pc s) s trace reached) :
    trace.length ≤ (expectedTrace place s (nodeIndex place s)).length ∧
      Stable place (tableRegion place s) s reached := by
  obtain ⟨_, witness, returned, _, _⟩ := run_call entry.call
  have measured := match_prefix entry.returnOutside witness returned replay
  exact ⟨measured.1, measured.2.1⟩

private theorem fetch_site_of_trace {base : Address} {s final : Machine}
    {trace : List Observation} {event : Observation}
    (run : Replay base s trace final) (found : event ∈ trace) :
    ∃ site ∈ sites, event.fetches = granulesAt (base + BitVec.ofNat 64 site.offset) site.encoding := by
  induction run with
  | done => simp at found
  | next site member _ _ _ _ _ ih =>
    rcases List.mem_cons.mp found with head | tail
    · exact ⟨site, member, by rw [head]; rfl⟩
    · exact ih tail

theorem permitted_fetch {place : Placement} {s final : Machine} {trace : List Observation}
    (entry : Entry place s) (run : Completed s final trace)
    (event : Observation) (found : event ∈ trace)
    (access : Address × Nat) (accessed : access ∈ event.fetches) :
    Span (codeExtent s) access.1 access.2 ∧
      ∀ i < access.2, place.executable (access.1 + BitVec.ofNat 64 i) := by
  obtain ⟨site, member, fetches⟩ := fetch_site_of_trace run.1 found
  obtain ⟨wordBound, _, halfBound⟩ := site_bounds member
  have length : linkedBytes.length ≤ executableExtent := by decide +kernel
  have contained : Span (codeExtent s) access.1 access.2 := by
    rw [fetches] at accessed
    unfold granulesAt at accessed
    split at accessed
    · rename_i aligned
      simp only [List.mem_singleton] at accessed
      subst access
      exact code_span (pc s) entry.call.env.valid site.offset 4 (wordBound (relative_word_aligned (pc s) site.offset entry.call.env.aligned aligned))
    · cases e : site.encoding
      · rw [e, List.mem_singleton] at accessed
        subst access
        exact code_span (pc s) entry.call.env.valid site.offset 2 (by omega)
      · have baseBound := site_base_bound member e
        rw [e] at accessed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at accessed
        rcases accessed with low | high
        · subst access
          exact code_span (pc s) entry.call.env.valid site.offset 2 (by omega)
        · subst access
          change Span (codeExtent s)
            (pc s + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 2) 2
          rw [address_offset]
          exact code_span (pc s) entry.call.env.valid (site.offset + 2) 2 (by omega)
  exact ⟨contained, fun i inside => entry.call.env.platform.executeGrant _ (contained i inside)⟩

end Discv5.Requirements.NodeRemove.RISCV64
