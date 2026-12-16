import Proofs.Discv5SendPacketX86_64Frame

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

theorem prepared_registers (s : Cpu) :
    (actionEntryState s).regs.rbx = s.regs.rsi ∧
    (actionEntryState s).regs.rbp = packetBase s ∧
    (actionEntryState s).regs.r12 = s.mem.readSize .q (lengthField s) :=
  ⟨rfl, rfl, rfl⟩

theorem copy_kept_fields {s t : Cpu} (kept : Discv5.Copy.X86_64.kept t = Discv5.Copy.X86_64.kept s) :
    t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ ReturnedEffects s t :=
  by
    have base := congrArg (fun u : Cpu => u.regs.rbp) kept
    have len := congrArg (fun u : Cpu => u.regs.r12) kept
    have out := congrArg (fun u : Cpu => u.regs.r13) kept
    have df := congrArg (fun u : Cpu => u.flags.df) kept
    have fs := congrArg Cpu.fsBase kept
    have gs := congrArg Cpu.gsBase kept
    have oracle := congrArg (fun u : Cpu => u.oracle.bits) kept
    exact ⟨base, len, out, df, fs, gs, oracle⟩

theorem effects_trans {s t u : Cpu} (a : ReturnedEffects s t) (b : ReturnedEffects t u) :
    ReturnedEffects s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem endpoint_effects_bridge (s v w : Cpu) (effect : ReturnedEffects (endpointEntryState s v) w) :
    ReturnedEffects v w :=
  ⟨effect.1.trans rfl, effect.2.1.trans rfl, effect.2.2.1.trans rfl, effect.2.2.2.trans rfl⟩

theorem packet_effects_bridge (s v w : Cpu) (effect : ReturnedEffects (packetEntryState s v) w) :
    ReturnedEffects v w :=
  ⟨effect.1.trans rfl, effect.2.1.trans rfl, effect.2.2.1.trans rfl, effect.2.2.2.trans rfl⟩

structure Accepted (g : Grants) (s : Cpu) (trace : Transcript) (t : Cpu) where
  actionOut : Cpu
  endpointOut : Cpu
  packetOut : Cpu
  before : trace.before = enterTrace s
  endpointSetup : trace.payload = endpointTrace s
  packetSetup : trace.packetSetup = packetTrace s (actionBytes s).base
  after : trace.after = returnTrace s
  actionRun : Discv5.Action.X86_64.Completed (actionEntryState s) actionOut trace.action
  firstEntry : Discv5.Copy.X86_64.Entry (copyGrants g) (endpointEntryState s actionOut)
  firstRun : Discv5.Copy.X86_64.Completed (endpointEntryState s actionOut) endpointOut trace.endpointCopy
  secondEntry : Discv5.Copy.X86_64.Entry (copyGrants g) (packetEntryState s endpointOut)
  secondRun : Discv5.Copy.X86_64.Completed (packetEntryState s endpointOut) packetOut trace.copy
  allocation : actionOut.regs.rax = (actionBytes s).base
  endpointSource : actionOut.regs.rbx = s.regs.rsi
  packetBaseReg : endpointOut.regs.rbp = packetBase s
  packetLengthReg : endpointOut.regs.r12 = s.mem.readSize .q (lengthField s)
  outputReg : endpointOut.regs.r13 = (actionBytes s).base
  firstFrame : AuthorityFrame s actionOut.mem
  secondFrame : AuthorityFrame s endpointOut.mem
  exitState : t = returned s packetOut
  finalMem : t.mem = packetOut.mem
  completed : Completed s t trace
  live : t.ms = none
  pc : t.rip = continuation s
  sp : t.regs.rsp = s.regs.rsp + 8#64
  registers : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  effects : ReturnedEffects s t
  bound : trace.length ≤ 2740

theorem accepted_run {g : Grants} {actual : Nat} {s : Cpu} (action : CheckedAction) (copy : CheckedCopy)
    (entry : Entry g actual s) (fits : Fits s) :
    ∃ t trace, Nonempty (Accepted g s trace t) := by
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, ta, acted, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨pc, live, sp, regs⟩ := action.abi g actual u v ta valid acted
  have effectA : ReturnedEffects s v :=
    action_effects_bridge s v (action.effects g actual u v ta valid acted)
  obtain ⟨boundary, data⟩ := checked_result entry (action.reference g actual u v ta valid acted)
  rw [if_pos fits] at data
  have out := data.1
  have initialized := prepared_registers s
  have src := (regs .rbx (by simp)).trans initialized.1
  have buf := (regs .rbp (by simp)).trans initialized.2.1
  have len := (regs .r12 (by simp)).trans initialized.2.2
  have framed := outer_frame entry boundary
  have passed := endpoint_path entry framed live (pc.trans (action_continuation s))
    (sp.trans (action_return_stack s)) (out ▸ nonzero_output entry fits)
  let c := endpointEntryState s v
  have firstEntry := endpoint_copy_entry entry fits out src live (effectA.1.trans entry.forward) framed
  obtain ⟨w, te, copied, wLive, eLength⟩ := (copy.termination (copyGrants g) c firstEntry).1
  obtain ⟨keptE, spE, pcE⟩ := copy.abi (copyGrants g) c w te firstEntry copied
  obtain ⟨bufE, lenE, outE, effectE⟩ := copy_kept_fields keptE
  have pbase : w.regs.rbp = packetBase s := bufE.trans buf
  have plen : w.regs.r12 = s.mem.readSize .q (lengthField s) := lenE.trans len
  have pout : w.regs.r13 = (actionBytes s).base := outE.trans out
  have keepE := (copy.memorySafety (copyGrants g) c w te firstEntry copied).2
  have framedE := preserve_frame entry fits (endpoint_copy_span entry fits out) framed keepE
  have savedE := preserve_saved entry fits (endpoint_copy_span entry fits out) (action_saved entry boundary) keepE
  have effectWE : ReturnedEffects s w := effects_trans effectA (endpoint_effects_bridge s v w effectE)
  have passedP := packet_path entry framedE (payload_frame entry fits framedE pout) wLive
    (pcE.trans (call_continuation s (endpointArgs s v) (endpointResume s.rip)))
    (spE.trans (action_return_stack s))
  let d := packetEntryState s w
  have secondEntry := packet_copy_entry entry fits pout pbase plen wLive (effectWE.1.trans entry.forward) framedE
  obtain ⟨x, tp, copiedP, xLive, pLength⟩ := (copy.termination (copyGrants g) d secondEntry).1
  obtain ⟨keptP, spP, pcP⟩ := copy.abi (copyGrants g) d x tp secondEntry copiedP
  have effectP := packet_effects_bridge s w x (copy_kept_fields keptP).2.2.2
  have keepP := (copy.memorySafety (copyGrants g) d x tp secondEntry copiedP).2
  have framedP := preserve_frame entry fits (packet_copy_span entry fits pout plen)
    (payload_frame entry fits framedE pout) keepP
  have savedP := preserve_saved entry fits (packet_copy_span entry fits pout plen)
    (length_store_saved entry fits pout savedE) keepP
  have ready : ReturnReady s x := ⟨pcP.trans (call_continuation s (packetArgs s w) (packetResume s.rip)),
    xLive, spP.trans (action_return_stack s), framedP, savedP⟩
  let t := returned s x
  let trace : Transcript := ⟨enterTrace s, ta, endpointTrace s, te, packetTrace s w.regs.r13, tp, returnTrace s⟩
  have finished : Completed s t trace :=
    .emitted (a := u) (b := v) (c := c) (d := w) (e := d) (f := x) (t := t)
      (before := enterTrace s) (payload := endpointTrace s) (packetSetup := packetTrace s w.regs.r13)
      (after := returnTrace s) (action := ta) (endpointCopied := te) (copied := tp)
      (prepare entry) rfl (action_continuation s) acted (out ▸ nonzero_output entry fits)
      passed rfl (call_continuation s (endpointArgs s v) (endpointResume s.rip)) copied
      passedP rfl (call_continuation s (packetArgs s w) (packetResume s.rip)) copiedP
      (return_path entry ready) rfl
  refine ⟨t, trace, ⟨v, w, x, rfl, rfl, congrArg (packetTrace s) pout, rfl, acted, firstEntry, copied,
    secondEntry, copiedP, out, src, pbase, plen, pout, framed, framedE, rfl, returned_memory _ _,
    finished, ?_, rfl, rfl, return_saved s x, returned_effects (effects_trans effectWE effectP), ?_⟩⟩
  · change (popState s x 6).ms = none
    rw [pop_state_live]
    exact xLive
  · change 35 + ta.length + te.length + tp.length ≤ 2740
    change ta.length ≤ 40 + Discv5.Action.X86_64.size u at actionLength
    rw [request_size entry] at actionLength
    change te.length = 32 + 4 at eLength
    change tp.length = w.regs.r12.toNat + 4 at pLength
    rw [plen] at pLength
    have limit := entry.lengthLimit
    have rounded := (packet_length_bounds (packetLength s)).2.1
    change tp.length = packetLength s + 4 at pLength
    omega

end Discv5.SendPacket.X86_64
