import ImportedProofs.Discv5ChallengeNew.X86_64.ABI

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

/-- Only the public address layout, occupancy flags and first matching slot
are needed to fix the observations. Source, endpoint, packet and key bytes,
the clock, random counters, and sequence values can differ. -/
structure PublicInputs (s t : Cpu) : Prop where
  base : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  returned : continuation s = continuation t
  scratchBase : scratch s = scratch t
  stateBase : root s = root t
  slot : challenge s = challenge t
  occupied : ∀ i < NodeFind.slotCount,
    (((input s).nodes i).marker != 0#8) = (((input t).nodes i).marker != 0#8)
  matchIndex : matchedSlot s = matchedSlot t

theorem PublicInputs.callSlot {s t : Cpu} (same : PublicInputs s t) :
    callSlot s = callSlot t := by simp [X86_64.callSlot, same.stack]

theorem PublicInputs.copy {site : CopySite} {s t u v : Cpu} (same : PublicInputs s t)
    (left : CopyCall site s u) (right : CopyCall site t v) :
    Copy.X86_64.PublicEq u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left.pc, right.pc, same.base]
  · rw [left.destinationArg, right.destinationArg]
    cases site <;> simp [CopySite.destination, part, writtenSlot, same.slot]
  · rw [left.sourceArg, right.sourceArg]
    cases site <;> simp [CopySite.source, endpointBytes, endpointAddress, senderBytes, senderAddress,
      nonceBytes, nonceAddress, protocolBytes, same.scratchBase, same.base]
  · apply BitVec.eq_of_toNat_eq
    rw [left.lengthArg, right.lengthArg]
    cases site <;> rfl
  · rw [left.sp, right.sp, same.callSlot]
  · rw [left.link, right.link, same.base]

theorem PublicInputs.draw {site : DrawSite} {s t u v : Cpu} (same : PublicInputs s t)
    (left : RandomCall site s u) (right : RandomCall site t v) :
    Random.X86_64.PublicInputs u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change u.regs.rdi = v.regs.rdi
    rw [left.state, right.state, same.stateBase]
  · change u.regs.rsi = v.regs.rsi
    rw [left.destination, right.destination]
    cases site <;> simp [DrawSite.destination, part, writtenSlot, same.slot]
  · apply BitVec.eq_of_toNat_eq
    exact left.length.trans right.length.symm
  · change u.regs.rsp = v.regs.rsp
    rw [left.sp, right.sp, same.callSlot]
  · change u.mem.readSize .q u.regs.rsp = v.mem.readSize .q v.regs.rsp
    rw [left.link, right.link, same.base]

theorem PublicInputs.lookup {s t u v : Cpu} {sha d a b} (same : PublicInputs s t)
    (le : Entry s sha d a) (re : Entry t sha d b) (left : FindCall s u) (right : FindCall t v) :
    NodeFind.X86_64.PublicEq u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left.pc, right.pc, same.base]
  · rw [left.sp, right.sp, same.callSlot]
  · rw [left.link, right.link, same.base]
  · rw [left.context, right.context, rootAddress, rootAddress, same.scratchBase]
  · unfold NodeFind.X86_64.needle
    rw [left.senderArg, right.senderArg, senderAddress, senderAddress, same.scratchBase]
  · rw [left.table le, right.table re, tableAddress, tableAddress, same.stateBase]
  · intro i bound
    rw [left.marker_same le i bound, right.marker_same re i bound]
    exact same.occupied i bound
  · rw [left.match_same le, right.match_same re, same.matchIndex]

theorem PublicInputs.store {s t u v : Cpu} (same : PublicInputs s t)
    (left : StoreCall s u) (right : StoreCall t v) : StoreBE.X86_64.SamePublic u v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left.output_eq, right.output_eq]
    simp [sequenceBytes, part, writtenSlot, same.slot]
  · rw [left.output_eq, right.output_eq]
  · rw [left.sp, right.sp, same.callSlot]
  · rw [left.link, right.link, same.base]

theorem public_copy_trace {s t u v uf vf : Cpu} {site : CopySite} {sha d a b}
    {x y} (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : CopyCall site s u) (right : CopyCall site t v)
    (runL : Copy.X86_64.Completed u uf x) (runR : Copy.X86_64.Completed v vf y) : x = y :=
  (_root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _
    (copy_entry le left) (copy_entry re right) (same.copy left right) runL runR).1

theorem public_draw_trace {s t u v uf vf : Cpu} {site : DrawSite} {sha d a b}
    {x y} (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : RandomCall site s u) (right : RandomCall site t v)
    (runL : Random.X86_64.Completed (randomBase s.rip) sha d a u uf x)
    (runR : Random.X86_64.Completed (randomBase t.rip) sha d b v vf y) : x = y := by
  have rightEntry := random_entry re right
  rw [← same.base] at rightEntry runR
  exact (_root_.X86_64.discv5_random.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _
    (random_entry le left) rightEntry (same.draw left right) runL runR).1

theorem public_find_trace {s t u v uf vf : Cpu} {sha d a b}
    {x y} (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : FindCall s u) (right : FindCall t v)
    (runL : NodeFind.X86_64.Completed u uf x) (runR : NodeFind.X86_64.Completed v vf y) : x = y :=
  (_root_.X86_64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _
    (find_entry le left) (find_entry re right) (same.lookup le re left right) runL runR).1

theorem public_store_trace {s t u v uf vf : Cpu} {sha d a b}
    {x y} (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : StoreCall s u) (right : StoreCall t v)
    (runL : StoreBE.X86_64.Call (storeBase s.rip) u uf x)
    (runR : StoreBE.X86_64.Call (storeBase t.rip) v vf y) : x = y := by
  have rightEntry := store_entry re right
  rw [← same.base] at rightEntry runR
  exact (_root_.X86_64.discv5_store_be.equal.publicTrace _ _ _ _ _ _ _
    (store_entry le left) rightEntry (same.store left right) runL runR).1

theorem Execution.public_calls {s t u v : Cpu} {sha d a b}
    (same : PublicInputs s t) (le : Entry s sha d a) (re : Entry t sha d b)
    (left : Execution s sha d a u) (right : Execution t sha d b v) :
    left.senderTrace = right.senderTrace ∧ left.endpointTrace = right.endpointTrace ∧
    left.ivTrace = right.ivTrace ∧ left.protocolTrace = right.protocolTrace ∧
    left.nonceTrace = right.nonceTrace ∧ left.idNonceTrace = right.idNonceTrace ∧
    left.findTrace = right.findTrace ∧ left.storeTrace = right.storeTrace :=
  ⟨public_copy_trace same le re left.senderCall right.senderCall left.senderRun right.senderRun,
   public_copy_trace same le re left.endpointCall right.endpointCall left.endpointRun right.endpointRun,
   public_draw_trace same le re left.ivCall right.ivCall left.ivRun right.ivRun,
   public_copy_trace same le re left.protocolCall right.protocolCall left.protocolRun right.protocolRun,
   public_copy_trace same le re left.nonceCall right.nonceCall left.nonceRun right.nonceRun,
   public_draw_trace same le re left.idNonceCall right.idNonceCall left.idNonceRun right.idNonceRun,
   public_find_trace same le re left.findCall right.findCall left.findRun right.findRun,
   public_store_trace same le re left.storeCall right.storeCall left.storeRun right.storeRun⟩

end Discv5.ChallengeNew.X86_64
