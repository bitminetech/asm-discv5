import ImportedProofs.Discv5SendWhoareyouX86_64.NativeWhole

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64

theorem scalarEvents_length (ops : List Instr) (s : Cpu) : (scalarEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [scalarEvents, List.length_cons, ih]

theorem CopyStage.count_eq {p : Program} {s pre : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {branch : Callee} (copy : CopyStage p scope env tick branch pre)
    (layout : CopyLayout s (called pre p.copy) branch) :
    copy.observations.length = (copyTarget s branch).bytes + 4 := by
  have count := congrArg Discv5.Baseline.Region.size layout.dst
  exact copy.cost.trans (congrArg (· + 4) count)

def bound : Nat := 49 + 122 + (40 + expandBudget + (26 + (229 + encrypt4Budget))) + 2740

theorem Execution.bounded {p : Program} {s out : Cpu} {scope : BorrowScope} {env : Environment scope}
    {challenge : Challenge} (run : Execution p s out scope env challenge) :
    run.cost ≤ bound := by
  have first := (run.mask.header.copied.count_eq (header_call s (by
    have live : s.ms = none := by
      cases run.mask.headerPath with
      | next live => exact live
    exact live) p.copy).2)
  have iv := run.packet.iv.copy.count_eq run.packet.iv.layout
  have wire := run.packet.masked.copy.count_eq run.packet.masked.layout
  change run.mask.header.copied.observations.length = 51 at first
  change run.packet.iv.copy.observations.length = 20 at iv
  change run.packet.masked.copy.observations.length = 51 at wire
  unfold Execution.cost ThroughSend.nextTick CopyTail.nextTick ThroughMask.nextTick bound
  have cost := run.send.send.total
  simp only [scalarEvents_length]
  change 0 + 20 + 1 + run.mask.header.copied.observations.length + 4 + 1 + run.mask.trace.length + 7 + 1 +
    run.packet.iv.copy.observations.length + 3 + 1 + run.packet.masked.copy.observations.length + 2 + 1 +
    (run.send.send.chunks.map SendPath.Trace.length).sum + 8 ≤ _
  have ctr := run.mask.budget
  have send := run.send.send.cost
  omega

def Complete (p : Program) {scope : BorrowScope} (env : Environment scope) (initial out : Cpu)
    (trace : List NativeEvent) : Prop :=
  NativeRun p env (initial.mem.readSize .q initial.regs.rsp) 0 initial trace out ∧
    out.rip = initial.mem.readSize .q initial.regs.rsp

theorem Entry.complete {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    (env : Environment (p.scope s actual)) :
    ∃ out trace, Complete p env s out trace ∧ trace.length ≤ bound ∧ Returned s out ∧ publication s out challenge ∧ PlatformEffects s out := by
  obtain ⟨out, ⟨execution⟩, abi, result, effect⟩ := entry.execute env
  obtain ⟨trace, _, cost, native⟩ := execution.native entry links
  exact ⟨out, trace, ⟨native, abi.link⟩, cost.trans_le execution.bounded, abi, result, effect⟩

theorem Entry.correct {p : Program} {a : Authority} {actual : Nat} {s out : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (links : LinkedTexts p)
    {env : Environment (p.scope s actual)} {trace : List NativeEvent}
    (run : Complete p env s out trace) :
    trace.length ≤ bound ∧ Returned s out ∧ publication s out challenge ∧ PlatformEffects s out := by
  obtain ⟨computed, events, finished, steps, abi, result, effect⟩ := entry.complete links env
  obtain ⟨rfl, rfl⟩ := run.1.unique links finished.1 run.2 finished.2
  exact ⟨steps, abi, result, effect⟩

end Discv5.SendWhoareyou.X86_64
