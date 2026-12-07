import Proofs.Discv5SendPacketX86_64Public

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem outside_accepted {g : Grants} {actual : Nat} {s t : Cpu} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s) (fits : Fits s)
    (run : Accepted g s trace t) (a : Address) (privateOut : ¬LocalWrite s a)
    (recordOut : ¬(actionBytes s).Contains a) (countOut : ¬(usedWord s).Contains a) :
    t.mem.read a = s.mem.read a := by
  have act := (checked_result entry (action.reference g actual (actionEntryState s)
    run.actionOut trace.action (action_entry entry) run.actionRun)).2
  rw [if_pos fits] at act
  have readEndpoint := (copy.memorySafety (copyGrants g) _ _ _ run.firstEntry run.firstRun).2
  have readPacket := (copy.memorySafety (copyGrants g) _ _ _ run.secondEntry run.secondRun).2
  have sourceArea := endpoint_copy_span entry fits run.allocation
  have packetArea := packet_copy_span entry fits run.outputReg run.packetLengthReg
  have callOut := call_slot_outside entry (fun h => privateOut (.inl h))
  rw [run.finalMem]
  exact (keeps_call_byte (s := s) (v := packetArgs s run.endpointOut) (w := run.packetOut)
    (resume := packetResume s.rip) a readPacket (fun h => recordOut (packetArea a h)) callOut).trans
    ((length_store_keeps entry fits run.outputReg recordOut).trans
      ((keeps_call_byte (s := s) (v := endpointArgs s run.actionOut) (w := run.endpointOut)
        (resume := endpointResume s.rip) a readEndpoint (fun h => recordOut (sourceArea a h)) callOut).trans
        ((act.2.2.2 a (fun h => privateOut (.inr h)) recordOut countOut).trans
          (action_frame entry a (fun h => privateOut (.inl h))))))

structure Facts (g : Grants) (s t : Cpu) (trace : Transcript) : Prop where
  completed : Completed s t trace
  bound : trace.length ≤ 2740
  abi : t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  effects : ReturnedEffects s t
  reference : ∀ destination padding packet, Inputs s destination padding packet → Result s t destination padding packet
  outside : ∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a →
    t.mem.read a = s.mem.read a

theorem facts {g : Grants} {actual : Nat} {s : Cpu} (action : CheckedAction) (copy : CheckedCopy)
    (entry : Entry g actual s) : ∃ t trace, Facts g s t trace := by
  by_cases fits : Fits s
  · obtain ⟨t, trace, ⟨run⟩⟩ := accepted_run action copy entry fits
    exact ⟨t, trace, run.completed, run.bound, ⟨run.live, run.pc, run.sp, run.registers⟩, run.effects,
      fun _ _ _ => accepted_result action copy entry fits run, outside_accepted action copy entry fits run⟩
  · obtain ⟨t, trace, ⟨run⟩⟩ := rejected_run action entry fits
    refine ⟨t, trace, run.completed, run.bound, ⟨run.live, run.pc, run.sp, run.registers⟩,
      run.effects, ?_, fun a localOut _ _ => run.rollback a localOut⟩
    intro destination padding packet inputs
    unfold Result reference
    rw [inputs.packetLength, Action.reference_short (Nat.lt_of_not_ge fits)]
    exact run.rollback

theorem facts_of_completed {g : Grants} {actual : Nat} {s t : Cpu} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s)
    (completed : Completed s t trace) : Facts g s t trace := by
  obtain ⟨u, events, run⟩ := facts action copy entry
  obtain ⟨rfl, rfl⟩ := completed_unique action entry completed run.completed
  exact run

theorem outside_public {s u : Cpu} (pub : SamePublic s u) :
    LocalWrite s = LocalWrite u ∧ actionBytes s = actionBytes u ∧ usedWord s = usedWord u := by
  obtain ⟨pc, sp, ret, ep, len, buf, scratch, output, capacity, used⟩ := pub
  constructor
  · funext a
    simp only [LocalWrite, stack, actionStack, sp]
  constructor
  · unfold actionBytes Discv5.Action.X86_64.output
    rw [output, used, len]
  · unfold usedWord Discv5.Action.X86_64.countField
    rw [output]

theorem equal_contract (action : CheckedAction) (copy : CheckedCopy) : Equal requirements where
  reference := by
    intro g actual s t trace destination padding packet entry inputs completed
    exact (facts_of_completed action copy entry completed).reference destination padding packet inputs
  abi := by
    intro g actual s t trace entry completed
    exact (facts_of_completed action copy entry completed).abi
  memorySafety := memory_grants action copy
  termination := by
    intro g actual s entry
    obtain ⟨t, trace, run⟩ := facts action copy entry
    exact ⟨t, trace, run.completed, run.bound, fun _ _ other => completed_unique action entry other run.completed⟩
  concurrency := by
    intro g actual s u t trace destination padding packet entry second pub _ inputs completed
    obtain ⟨v, other, run⟩ := facts action copy second
    have equal := public_trace action copy g actual s u t v trace other entry second pub completed run.completed
    cases equal
    exact ⟨v, run.completed, run.reference destination padding packet inputs⟩
  publicTrace := public_trace action copy
  disclosure := by
    intro g actual s u t v trace other entry second pub completed completed'
    refine ⟨public_trace action copy g actual s u t v trace other entry second pub completed completed', ?_⟩
    intro a localOut recordOut countOut
    obtain ⟨localEq, recordEq, countEq⟩ := outside_public pub
    exact ⟨(facts_of_completed action copy entry completed).outside a localOut recordOut countOut,
      (facts_of_completed action copy second completed').outside a
        (localEq ▸ localOut) (recordEq ▸ recordOut) (countEq ▸ countOut)⟩
  timing := by
    intro body act move g actual s u t v trace other entry second pub completed completed'
    rw [public_trace action copy g actual s u t v trace other entry second pub completed completed']
  effects := by
    intro g actual s t trace entry completed
    exact (facts_of_completed action copy entry completed).effects

end Discv5.SendPacket.X86_64
