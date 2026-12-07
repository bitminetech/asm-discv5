import Proofs.Discv5SendPacketX86_64Grants

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem action_public {g : Grants} {actual : Nat} {s u : Cpu} (left : Entry g actual s) (right : Entry g actual u)
    (pub : SamePublic s u) :
    Discv5.Action.X86_64.SamePublic (actionEntryState s) (actionEntryState u) := by
  obtain ⟨pc, sp, _, _, count, _, scratch, buffer, capacity, used⟩ := pub
  obtain ⟨ascratch, abuffer, acapacity, aused⟩ := decoded_entry left
  obtain ⟨bscratch, bbuffer, bcapacity, bused⟩ := decoded_entry right
  exact ⟨congrArg actionPC pc, congrArg (· - 64#64) sp, (action_continuation s).trans ((congrArg actionResume pc).trans (action_continuation u).symm),
    ascratch.trans (scratch.trans bscratch.symm), abuffer.trans (buffer.trans bbuffer.symm),
    acapacity.trans (capacity.trans bcapacity.symm), aused.trans (used.trans bused.symm), (request_size left).trans ((congrArg length count).trans (request_size right).symm)⟩

theorem output_public {s u : Cpu} (pub : SamePublic s u) : (actionBytes s).base = (actionBytes u).base := by
  obtain ⟨_, _, _, _, _, _, _, buffer, _, used⟩ := pub
  change Discv5.Action.X86_64.output s = Discv5.Action.X86_64.output u
  unfold Discv5.Action.X86_64.output
  rw [buffer, used]

theorem fits_public {s u : Cpu} (pub : SamePublic s u) : Fits s ↔ Fits u := by
  obtain ⟨_, _, _, _, count, _, _, _, capacity, used⟩ := pub
  unfold Fits
  rw [capacity, used, count]

theorem enter_public {s u : Cpu} (pub : SamePublic s u) : enterTrace s = enterTrace u := by
  obtain ⟨pc, sp, _, base, _, context, _⟩ := pub
  simp only [enterTrace, spillTrace, spillEvent, plain, writeAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp, readAccess, lengthField, context]

theorem finish_public {s u : Cpu} (pub : SamePublic s u) : returnTrace s = returnTrace u := by
  obtain ⟨pc, sp, _⟩ := pub
  simp only [returnTrace, popTrace, popEvent, plain, readAccess, sitePC,
    Discv5.Bucket.X86_64.spillAddress, pc, sp]

theorem plain_public {s u : Cpu} (pub : SamePublic s u) (i : Site) : plain s i = plain u i := by
  simp only [plain, sitePC, pub.1]

theorem endpoint_public {s u : Cpu} (pub : SamePublic s u) : endpointTrace s = endpointTrace u := by
  simp only [endpointTrace, plain, writeAccess, sitePC, pub.1, pub.2.1,
    Discv5.Bucket.X86_64.spillAddress]

theorem packet_public {s u : Cpu} (pub : SamePublic s u) :
    packetTrace s (actionBytes s).base = packetTrace u (actionBytes u).base := by
  simp only [packetTrace, plain, writeAccess, sitePC, pub.1, pub.2.1, output_public pub,
    Discv5.Bucket.X86_64.spillAddress]

theorem copy_public {s u v w : Cpu} (pub : SamePublic s u)
    (resume : Address → Address)
    (addresses : (copyCall s v (resume s.rip)).regs.rdi = (copyCall u w (resume u.rip)).regs.rdi)
    (sources : (copyCall s v (resume s.rip)).regs.rsi = (copyCall u w (resume u.rip)).regs.rsi)
    (sizes : (copyCall s v (resume s.rip)).regs.rdx = (copyCall u w (resume u.rip)).regs.rdx) :
    Discv5.Copy.X86_64.PublicEq (copyCall s v (resume s.rip)) (copyCall u w (resume u.rip)) :=
  ⟨congrArg copyPC pub.1, addresses, sources, sizes, congrArg (· - 64#64) pub.2.1,
    (call_continuation s v _).trans ((congrArg resume pub.1).trans (call_continuation u w _).symm)⟩

theorem public_trace (action : CheckedAction) (copy : CheckedCopy) : requirements.publicTrace := by
  intro g actual s u t v trace other entry second pub complete₁ complete₂
  by_cases fits : Fits s
  · obtain ⟨a, ta, ⟨left⟩⟩ := accepted_run action copy entry fits
    obtain ⟨b, tb, ⟨right⟩⟩ := accepted_run action copy second ((fits_public pub).mp fits)
    obtain ⟨rfl, rfl⟩ := completed_unique action entry complete₁ left.completed
    obtain ⟨rfl, rfl⟩ := completed_unique action second complete₂ right.completed
    have eqAction := action.publicTrace g g actual actual _ _ _ _ _ _
      (action_entry entry) (action_entry second) (action_public entry second pub) left.actionRun right.actionRun
    have ep := copy_public (v := endpointArgs s left.actionOut) (w := endpointArgs u right.actionOut) pub endpointResume
      (show left.actionOut.regs.rax + 16#64 = right.actionOut.regs.rax + 16#64 by
        rw [left.allocation, right.allocation, output_public pub])
      (show left.actionOut.regs.rbx = right.actionOut.regs.rbx by
        rw [left.endpointSource, right.endpointSource, pub.2.2.2.1]) rfl
    have eqEndpoint := copy.publicTrace (copyGrants g) (copyGrants g) _ _ _ _ _ _
      left.firstEntry right.firstEntry ep left.firstRun right.firstRun
    have size := pub.2.2.2.2.1
    have base := pub.2.2.2.2.2.1
    have pp := copy_public (v := packetArgs s left.endpointOut) (w := packetArgs u right.endpointOut) pub packetResume
      (show left.endpointOut.regs.r13 + 56#64 = right.endpointOut.regs.r13 + 56#64 by
        rw [left.outputReg, right.outputReg, output_public pub])
      (show left.endpointOut.regs.rbp + 24#64 = right.endpointOut.regs.rbp + 24#64 by
        rw [left.packetBaseReg, right.packetBaseReg, base])
      (show left.endpointOut.regs.r12 = right.endpointOut.regs.r12 by
        rw [left.packetLengthReg, right.packetLengthReg]
        exact BitVec.eq_of_toNat_eq size)
    have eqPacket := copy.publicTrace (copyGrants g) (copyGrants g) _ _ _ _ _ _
      left.secondEntry right.secondEntry pp left.secondRun right.secondRun
    cases trace
    cases other
    congr
    all_goals first
      | exact left.before.trans ((enter_public pub).trans right.before.symm)
      | exact eqAction
      | exact left.endpointSetup.trans ((endpoint_public pub).trans right.endpointSetup.symm)
      | exact eqEndpoint.1
      | exact left.packetSetup.trans ((packet_public pub).trans right.packetSetup.symm)
      | exact eqPacket.1
      | exact left.after.trans ((finish_public pub).trans right.after.symm)
  · obtain ⟨a, ta, ⟨left⟩⟩ := rejected_run action entry fits
    obtain ⟨b, tb, ⟨right⟩⟩ := rejected_run action second (fun f => fits ((fits_public pub).mpr f))
    obtain ⟨rfl, rfl⟩ := completed_unique action entry complete₁ left.completed
    obtain ⟨rfl, rfl⟩ := completed_unique action second complete₂ right.completed
    have eqAction := action.publicTrace g g actual actual _ _ _ _ _ _
      (action_entry entry) (action_entry second) (action_public entry second pub) left.actionRun right.actionRun
    have eqBranch : trace.payload = other.payload := by
      rw [left.branch, right.branch, plain_public pub 15, plain_public pub 16]
    cases trace
    cases other
    congr
    all_goals first
      | exact left.before.trans ((enter_public pub).trans right.before.symm)
      | exact eqAction
      | exact eqBranch
      | exact left.endpointCopy.trans right.endpointCopy.symm
      | exact left.packetSetup.trans right.packetSetup.symm
      | exact left.packetCopy.trans right.packetCopy.symm
      | exact left.after.trans ((finish_public pub).trans right.after.symm)

end Discv5.SendPacket.X86_64
