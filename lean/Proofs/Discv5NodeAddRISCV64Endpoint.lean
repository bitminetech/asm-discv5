import Proofs.Discv5NodeAddRISCV64EndpointLease
import Equal.Discv5ENREndpointRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (Observation GPR)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

open Discv5.ENREndpoint.RISCV64 in
private theorem writes_present (p : ENREndpoint.RISCV64.Placement) (s : Machine)
    (es : List Footprint) (a : Address) (h : s.mem[a.toNat]?.isSome) :
    (writeEvents p s es).mem[a.toNat]?.isSome := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih (storeEffect p s e.write)
    cases e.write with
    | none => exact h
    | some w => exact writeRAM_present s (p.backing w.virtual) w.width w.bytes a h

theorem endpoint_entry {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    let t := endpointEntered p s base
    Discv5.ENREndpoint.RISCV64.Entry (endpointPlacement p t) t := by
  let t := endpointEntered p s base
  obtain ⟨_, frame, pc, link⟩ := endpoint_prepared entry
  obtain ⟨sp, _, input, output, record, _, _⟩ := endpoint_registers entry
  obtain ⟨a3, a4, x13, x14⟩ := entry.platform.argumentTemporaries
  apply endpoint_entry_at entry frame pc link input output sp
  let rf : Discv5.ENREndpoint.RISCV64.Registers
    | .zero => 0
    | .ra => resumePC base 38
    | .a0 => enrBase s
    | .a1 => (endpointBuffer s).base
    | .a2 => recordBase s
    | .a3 => a3
    | .a4 => a4
  refine ⟨rf, ?_⟩
  intro r
  cases r
  · rfl
  · exact link
  · exact record
  · exact (endpoint_temporary p s base .x13 (.inl rfl)).trans x13
  · exact (endpoint_temporary p s base .x14 (.inr rfl)).trans x14
  · exact input
  · exact output

theorem endpoint_replay {p : Placement} {initial start finish : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    {trace : List Observation}
    (replay : Discv5.ENREndpoint.RISCV64.Replay (childPC base .endpoint) (resumePC base 38)
      start trace finish) :
    Replay base (continuation initial) start (trace.map endpointAccess) finish := by
  induction replay with
  | done => exact .done _
  | @next s t u tail site member pc inside fetched decoded retired _ rest =>
    obtain ⟨i, same⟩ := Discv5.ENREndpoint.RISCV64.site_for member
    have offset := Discv5.ENREndpoint.RISCV64.site_offset i
    rw [same] at offset
    have text : Text base (childPC base .endpoint + BitVec.ofNat 64 site.offset) := by
      refine ⟨childCode base .endpoint, by simp [codeRegions], ?_⟩
      exact Discv5.RISCV64.LinkedFetch.offset_in_region
        (entry.textValid (childCode base .endpoint) (by simp [codeRegions])) offset
    have running : s.regs.get? .PC ≠ some (continuation initial) := fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.endpoint (.next site member pc inside fetched decoded retired (.done _))) rest

theorem endpoint_run {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    let u := endpointEntered p s base
    ∃ (t : Machine) (trace : List Observation), Replay base (continuation s) u (trace.map endpointAccess) t ∧ trace.length ≤ 32 ∧
      t.regs.get? .PC = some (resumePC base 38) ∧ Frame p s t ∧
      Discv5.ENREndpoint.RISCV64.Kept u t ∧
      (∀ physical, ¬Discv5.ENREndpoint.RISCV64.Owned (endpointPlacement p u) (endpointBuffer s).base physical →
        t.mem[physical.toNat]? = u.mem[physical.toNat]?) ∧
      (t.regs.get? .x10 = some (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.RISCV64.fields (endpointPlacement p u).mapping (enrBase s))).1 ∧
      Discv5.ENREndpoint.RISCV64.readEndpoint (endpointPlacement p u) t (endpointBuffer s).base =
        (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.RISCV64.fields (endpointPlacement p u).mapping (enrBase s))).2) ∧
      Discv5.ENREndpoint.RISCV64.Completed u t trace := by
  let u := endpointEntered p s base
  let place := endpointPlacement p u
  obtain ⟨_, frame, pc, link⟩ := endpoint_prepared entry
  obtain ⟨_, _, input, output, _, _, _⟩ := endpoint_registers entry
  have childEntry := endpoint_entry entry
  have eqPC : Discv5.ENREndpoint.RISCV64.pc u = childPC base .endpoint := by
    change ((endpointEntered p s base).regs.get? .PC).getD 0 = childPC base .endpoint
    rw [pc]
    rfl
  have eqLink : Discv5.ENREndpoint.RISCV64.link u = resumePC base 38 := by
    change ((endpointEntered p s base).regs.get? .x1).getD 0 = resumePC base 38
    rw [link]
    rfl
  have eqSource : Discv5.ENREndpoint.RISCV64.source u = enrBase s := by
    change ((endpointEntered p s base).regs.get? .x10).getD 0 = enrBase s
    rw [input]
    rfl
  have eqDest : Discv5.ENREndpoint.RISCV64.destination u = (endpointBuffer s).base := by
    change ((endpointEntered p s base).regs.get? .x11).getD 0 = (endpointBuffer s).base
    rw [output]
    rfl
  have theoremEqual := RISCV64.discv5_enr_endpoint.equal
  obtain ⟨t, trace, completed, bound, _, _⟩ := theoremEqual.termination place u childEntry
  have abi := (theoremEqual.abi place u t trace childEntry completed).1
  have outside := (theoremEqual.memorySafety place u t trace childEntry completed).2
  rw [eqDest] at outside
  have result := (theoremEqual.reference place u t trace childEntry completed).1
  rw [eqSource, eqDest] at result
  have native := completed.1
  rw [eqPC, eqLink] at native
  have returned := completed.2
  rw [eqLink] at returned
  refine ⟨t, trace, endpoint_replay entry native, bound, returned, ⟨?_,?_⟩, abi, outside, result, completed⟩
  · have stable : Stable p s u := frame.1
    refine ⟨endpoint_kept stable abi, stable.2.trans ?_⟩
    refine ⟨?_,?_⟩
    · intro physical metadata
      apply outside
      rintro ⟨address, owns, equal⟩
      have write := endpoint_output entry owns
      exact metadata (equal ▸ (entry.platform.writeGrant _ write).2)
    · intro a h
      rw [(ENREndpoint.RISCV64.exact_completed childEntry completed).1.memory]
      exact writes_present _ _ _ _ h
  · intro physical denied
    apply Eq.trans _ (frame.2 physical denied)
    apply outside
    rintro ⟨address, owns, equal⟩
    exact denied ⟨address, endpoint_output entry owns, equal⟩

end Discv5.NodeAdd.RISCV64
