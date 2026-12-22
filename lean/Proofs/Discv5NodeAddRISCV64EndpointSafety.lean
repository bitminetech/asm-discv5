import Proofs.Discv5NodeAddRISCV64Endpoint

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.ENREndpoint.RISCV64 (Footprint Observation observationAt)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private theorem endpoint_script_safe {p : Placement} {s u t v : Machine}
    {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr)
    (boundary : Discv5.ENREndpoint.RISCV64.LinuxBoundary
      (endpointPlacement p u) (childPC base .endpoint) (enrBase s) (endpointBuffer s).base u)
    {events : List Footprint}
    (script : Discv5.ENREndpoint.RISCV64.Script (endpointPlacement p u)
      (childPC base .endpoint) (enrBase s) (endpointBuffer s).base (resumePC base 38) u t events v)
    (grant : ∀ e ∈ events, EventGranted p s base (endpointAccess (observationAt (childPC base .endpoint) e)))
    (frame : Frame p s t) (sp : t.regs.get? .x2 = some (localStack s).base) :
    SafeReplay p s base t ((events.map (observationAt (childPC base .endpoint))).map endpointAccess) v := by
  induction script with
  | done => exact .done ⟨stack_at_depth entry (n := 144) (by decide) sp, frame⟩
  | @next before after finish tail i rf stable known atPC atLink loan out head rest ih =>
    have stack := (head.kept.registers .x2 rfl).trans sp
    have outside (physical : Address) (notOwned :
        ¬Discv5.ENREndpoint.RISCV64.Owned (endpointPlacement p u) (endpointBuffer s).base physical) :
        after.mem[physical.toNat]? = before.mem[physical.toNat]? := by
      rw [head.memory]
      exact Discv5.ENREndpoint.RISCV64.effectFrame boundary ((Discv5.ENREndpoint.RISCV64.localAt i).write rf)
        out physical notOwned
    have framed : Frame p s after := by
      refine ⟨⟨endpoint_kept frame.1 head.kept, frame.1.2.trans ?_⟩, ?_⟩
      · have step := Discv5.ENREndpoint.RISCV64.stable_effect boundary _ out head.kept head.memory
        refine ⟨?_,step.2.1.present⟩
        intro physical metadata
        exact outside physical (by
          rintro ⟨address, writes, same⟩
          exact metadata (same ▸ (entry.platform.writeGrant _ (endpoint_output entry writes)).2))
      · intro physical denied
        refine Eq.trans (outside physical ?_) (frame.2 physical denied)
        rintro ⟨address, writes, same⟩
        exact denied ⟨address, endpoint_output entry writes, same⟩
    have first := grant _ (List.mem_cons_self ..)
    have later := ih (fun e listed => grant e (List.mem_cons_of_mem _ listed)) framed stack
    have single := SafeReplay.singleton
      ⟨stack_at_depth entry (n := 144) (by decide) sp, frame⟩
      ⟨stack_at_depth entry (n := 144) (by decide) stack, framed⟩ first
      (endpoint_replay entry head.replay)
    exact single.append later

theorem endpoint_safe {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) {trace : List Observation}
    (completed : Discv5.ENREndpoint.RISCV64.Completed (endpointEntered p s base) t trace) :
    SafeReplay p s base (endpointEntered p s base) (trace.map endpointAccess) t := by
  let u := endpointEntered p s base
  let place := endpointPlacement p u
  obtain ⟨_, frame, pc, link⟩ := endpoint_prepared entry
  obtain ⟨sp, _, input, output, _, _, _⟩ := endpoint_registers entry
  have child := endpoint_entry entry
  have eqPC : Discv5.ENREndpoint.RISCV64.pc u = childPC base .endpoint := by
    change ((endpointEntered p s base).regs.get? .PC).getD 0 = _
    rw [pc]; rfl
  have eqLink : Discv5.ENREndpoint.RISCV64.link u = resumePC base 38 := by
    change ((endpointEntered p s base).regs.get? .x1).getD 0 = _
    rw [link]; rfl
  have eqSource : Discv5.ENREndpoint.RISCV64.source u = enrBase s := by
    change ((endpointEntered p s base).regs.get? .x10).getD 0 = _
    rw [input]; rfl
  have eqDest : Discv5.ENREndpoint.RISCV64.destination u = (endpointBuffer s).base := by
    change ((endpointEntered p s base).regs.get? .x11).getD 0 = _
    rw [output]; rfl
  obtain ⟨verified, traceEq⟩ := Discv5.ENREndpoint.RISCV64.exact_completed child completed
  have script := verified.script
  rw [eqPC, eqLink, eqSource, eqDest] at script
  have boundary := child.boundary
  change Discv5.ENREndpoint.RISCV64.LinuxBoundary place
    (Discv5.ENREndpoint.RISCV64.pc u) (Discv5.ENREndpoint.RISCV64.source u)
    (Discv5.ENREndpoint.RISCV64.destination u) u at boundary
  rw [eqPC,eqSource,eqDest] at boundary
  rw [traceEq]
  unfold Discv5.ENREndpoint.RISCV64.programTrace
  rw [eqPC]
  apply endpoint_script_safe entry boundary script ?_ frame sp
  intro e listed
  have member : observationAt (Discv5.ENREndpoint.RISCV64.pc u) e ∈
      Discv5.ENREndpoint.RISCV64.programTrace place u := List.mem_map.mpr ⟨e,listed,rfl⟩
  have granted := Discv5.ENREndpoint.RISCV64.observations_granted child member
  rw [eqPC] at granted
  refine ⟨?_, ?_, ?_⟩
  · intro a w fetch i inside
    have own := (granted.1 (a,w) fetch i inside).1
    rw [eqPC] at own
    have text := endpoint_text own
    exact ⟨text,(entry.platform.execGrant _ text).1⟩
  · intro a w someRead i inside
    have own := ((granted.2.1 a w someRead).2.2 i inside).1
    rw [eqSource] at own
    have readable := endpoint_input entry own
    exact ⟨readable,(entry.platform.readGrant _ readable).1⟩
  · intro a w someWrite i inside
    have own := ((granted.2.2 a w someWrite).2.2 i inside).1
    rw [eqDest] at own
    have writable := endpoint_output entry own
    exact ⟨writable,(entry.platform.writeGrant _ writable).1⟩

end Discv5.NodeAdd.RISCV64
