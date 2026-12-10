import Requirements.Discv5SessionPutX86_64Boundary
import Proofs.Discv5SessionPutX86_64PolicyBridge
import Proofs.Discv5SessionPutX86_64PublicTail
import Proofs.Discv5SessionPutX86_64Access
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64 (SlotEffect Frame ABI PublicInputs privateStack outputSlot)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem expected_entry_complete {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s) :
    ∃ final events, Replay s.rip stop s events final ∧ final.rip = stop ∧
      SlotEffect s final ∧ Frame s final ∧ ABI s final ∧ events.length ≤ 157585 ∧
      (∀ e ∈ events, Permissions authority e ∧ ReadBound s e ∧ WriteBound s e ∧
        ∀ j < e.length, ImageByte s.rip (e.pc + BitVec.ofNat 64 j)) ∧
      (∀ mid before, Replay s.rip stop s before mid → before.length ≤ 157585 ∧ Ambient mid = Ambient s ∧
        (∀ e ∈ before, Permissions authority e ∧ ReadBound s e ∧ WriteBound s e) ∧
        ∃ suffix, events = before ++ suffix ∧ Replay s.rip stop mid suffix final) ∧
      ∀ mid before, Replay s.rip stop s before mid → ∀ a v,
        ¬ImageByte s.rip a → ¬ReadRegion s a → ¬(privateStack s).Contains a →
        ¬(outputSlot s).Contains a →
        ∃ suffix output, events = before ++ suffix ∧
          Replay s.rip stop {mid with mem := mid.mem.write a v} suffix output ∧ RelatedPatch final output a v := by
  have term := expected_termination entry.termination
  have caller := expected_regions entry.caller
  have p := payload_policy_from_regions term caller
  have valid := (selected_address_bounds s term.stage.tableNonzero term.stage.tableValid).2
  have regions := frame_regions_from_bounds s entry.lower valid
  have source := copy_sources_from_bounds s entry.lower valid caller.stackOutput caller.idStack caller.endpointStack caller.endpointSlot
  have clock := clock_source_from_regions s regions caller.clockStack caller.clockSlot
  have keys := key_sources_from_regions s regions caller.keyStack caller.keySlot
  exact entry_complete_access_peer p source clock keys regions entry.lower entry.upper
    entry.writeValid entry.readValid entry.clockValid entry.images entry.separate entry.clear
    entry.executable entry.readable entry.writable

theorem expected_entry_public_prefix
    {aa ab : Discv5.SessionFind.X86_64.Authority}
    {a1 a2 b1 b2 : Discv5.Copy.X86_64.Grants} {sa sb : Address} {a b : Cpu}
    (ea : Discv5.SessionPut.ExpectedX86_64.EntryPolicy aa a1 a2 sa a)
    (eb : Discv5.SessionPut.ExpectedX86_64.EntryPolicy ab b1 b2 sb b)
    (pub : PublicInputs a b) :
    ∀ ua ub traceA traceB, Replay a.rip sa a traceA ua → Replay b.rip sb b traceB ub →
      traceA.length = traceB.length → traceA = traceB := by
  have ta := expected_termination ea.termination
  have tb := expected_termination eb.termination
  have ca := expected_regions ea.caller
  have cb := expected_regions eb.caller
  have pa := payload_policy_from_regions ta ca
  have pb := payload_policy_from_regions tb cb
  have va := (selected_address_bounds a ta.stage.tableNonzero ta.stage.tableValid).2
  have vb := (selected_address_bounds b tb.stage.tableNonzero tb.stage.tableValid).2
  have ra := frame_regions_from_bounds a ea.lower va
  have rb := frame_regions_from_bounds b eb.lower vb
  have sourceA := copy_sources_from_bounds a ea.lower va ca.stackOutput ca.idStack ca.endpointStack ca.endpointSlot
  have sourceB := copy_sources_from_bounds b eb.lower vb cb.stackOutput cb.idStack cb.endpointStack cb.endpointSlot
  have clockA := clock_source_from_regions a ra ca.clockStack ca.clockSlot
  have clockB := clock_source_from_regions b rb cb.clockStack cb.clockSlot
  have keysA := key_sources_from_regions a ra ca.keyStack ca.keySlot
  have keysB := key_sources_from_regions b rb cb.keyStack cb.keySlot
  exact paired_prefix_trace_public pa pb sourceA sourceB clockA clockB keysA keysB ra rb
    ea.lower eb.lower ea.upper eb.upper ea.images eb.images ea.separate eb.separate ea.clear eb.clear pub


theorem expected_completed {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s t : Cpu} {events : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (done : Discv5.SessionPut.ExpectedX86_64.Completed stop s t events) :
    SlotEffect s t ∧ Frame s t ∧ ABI s t ∧ t.ms = none ∧ events.length ≤ 157585 ∧
      (∀ e ∈ events, Discv5.SessionPut.ExpectedX86_64.Granted authority s e) ∧
      Ambient t = Ambient s := by
  obtain ⟨final, all, run, pc, effect, frame, abi, size, access, progress, peer⟩ := expected_entry_complete entry
  obtain ⟨rfl, rfl⟩ := run.finished_unique done.1 pc done.2
  have ambient := (progress final all done.1).2.1
  have live : final.ms = none := by
    have p := expected_termination entry.termination
    obtain ⟨u, xs, ur, up, usp, urax, r15, r14, r13, r12, rbp, rbx, ulive, ret⟩ := entry_return_abi_from_bounds p (by have h := entry.lower; omega) entry.upper
    obtain ⟨rfl, _⟩ := done.1.finished_unique ur done.2 up
    exact ulive
  refine ⟨effect, frame, abi, live, size, ?_, ambient⟩
  intro e member
  obtain ⟨perm, reads, writes, fetches⟩ := access e member
  refine ⟨?_, ?_, ?_⟩
  · intro j hj; exact ⟨fetches j hj, perm.1 j hj⟩
  · intro p n h j hj; exact ⟨reads p n h j hj, perm.2.1 p n h j hj⟩
  · intro p n h j hj; exact ⟨writes p n h j hj, perm.2.2 p n h j hj⟩

end Discv5.SessionPut.X86_64
