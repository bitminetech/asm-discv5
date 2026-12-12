import ImportedProofs.Discv5SendWhoareyouX86_64.Publication

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64

structure Execution (p : Program) (s out : Cpu) (scope : BorrowScope) (env : Environment scope)
    (challenge : Challenge) where
  mask : ThroughMask p s scope env 0 challenge
  packet : ThroughPacket p s mask.result scope env mask.nextTick challenge
  send : ThroughSend p s packet.masked.copy.result scope env packet.masked.nextTick challenge
  postIV : Mem
  postIVCall : Mem
  postIVCopy : Mem
  postMasked : Mem
  postMaskedCall : Mem
  postMaskedCopy : Mem
  postSendSetup : Mem
  postSendCall : Mem
  postSend : Mem
  iv : Scheduled p.base p.words env mask.nextTick mask.result
    (scalarEvents Fragment.iv.instructions mask.result) {Fragment.iv.run mask.result with mem := postIV}
  ivCall : Scheduled p.base p.words env (mask.nextTick + (scalarEvents Fragment.iv.instructions mask.result).length)
    {Fragment.iv.run mask.result with mem := postIV}
    [CallEvent .copyIV p.base p.copy p.ctr p.send (Fragment.iv.run mask.result)]
    {called (Fragment.iv.run mask.result) p.copy with mem := postIVCall}
  ivCopy : CopySchedule.Scheduled p.copy (Callee.copyIV.resume p.base) env
    (mask.nextTick + (scalarEvents Fragment.iv.instructions mask.result).length + 1)
    {called (Fragment.iv.run mask.result) p.copy with mem := postIVCall} packet.iv.copy.observations
    {packet.iv.copy.result with mem := postIVCopy}
  masked : Scheduled p.base p.words env packet.iv.nextTick {packet.iv.copy.result with mem := postIVCopy}
    (scalarEvents Fragment.masked.instructions packet.iv.copy.result)
    {Fragment.masked.run packet.iv.copy.result with mem := postMasked}
  maskedCall : Scheduled p.base p.words env
    (packet.iv.nextTick + (scalarEvents Fragment.masked.instructions packet.iv.copy.result).length)
    {Fragment.masked.run packet.iv.copy.result with mem := postMasked}
    [CallEvent .copyMasked p.base p.copy p.ctr p.send (Fragment.masked.run packet.iv.copy.result)]
    {called (Fragment.masked.run packet.iv.copy.result) p.copy with mem := postMaskedCall}
  maskedCopy : CopySchedule.Scheduled p.copy (Callee.copyMasked.resume p.base) env
    (packet.iv.nextTick + (scalarEvents Fragment.masked.instructions packet.iv.copy.result).length + 1)
    {called (Fragment.masked.run packet.iv.copy.result) p.copy with mem := postMaskedCall} packet.masked.copy.observations
    {packet.masked.copy.result with mem := postMaskedCopy}
  sendSetup : Scheduled p.base p.words env packet.masked.nextTick {packet.masked.copy.result with mem := postMaskedCopy}
    (scalarEvents Fragment.send.instructions packet.masked.copy.result)
    {Fragment.send.run packet.masked.copy.result with mem := postSendSetup}
  sendCall : Scheduled p.base p.words env
    (packet.masked.nextTick + (scalarEvents Fragment.send.instructions packet.masked.copy.result).length)
    {Fragment.send.run packet.masked.copy.result with mem := postSendSetup}
    [CallEvent .sendPacket p.base p.copy p.ctr p.send (Fragment.send.run packet.masked.copy.result)]
    {called (Fragment.send.run packet.masked.copy.result) p.send with mem := postSendCall}
  sendPath : SendPath.Scheduled env p.send
    (packet.masked.nextTick + (scalarEvents Fragment.send.instructions packet.masked.copy.result).length + 1)
    {called (Fragment.send.run packet.masked.copy.result) p.send with mem := postSendCall} send.send.chunks
    {send.send.result with mem := postSend}
  leave : Scheduled p.base p.words env send.nextTick {send.send.result with mem := postSend}
    (scalarEvents Fragment.leave.instructions send.send.result) out
  held : KeepsBorrowed scope send.send.result.mem.read out.mem.read

def Execution.cost {p : Program} {s out : Cpu} {scope : BorrowScope} {env : Environment scope} {challenge : Challenge}
    (execution : Execution p s out scope env challenge) : Nat :=
  execution.send.nextTick + (scalarEvents Fragment.leave.instructions execution.send.send.result).length

set_option maxHeartbeats 5000000 in
theorem Entry.execute {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (env : Environment (p.scope s actual)) :
    ∃ out, Nonempty (Execution p s out (p.scope s actual) env challenge) ∧ Returned s out ∧ publication s out challenge ∧ PlatformEffects s out := by
  obtain ⟨mask⟩ := entry.through_mask env 0
  obtain ⟨packet⟩ := entry.through_packet mask
  obtain ⟨send⟩ := entry.through_send mask packet
  obtain ⟨pi, pic, piv, pm, pmc, pmm, iv, callIV, copyIV, masked, callMasked, copyMasked, packetHeld⟩ :=
    packet.scheduled mask.result.mem (fun _ _ => rfl)
  obtain ⟨postSendSetup, postSendCall, postSend, pre, call, ran, sendHeld⟩ := send.scheduled pmm packetHeld
  obtain ⟨returned, platform, _, finish⟩ := entry.leave_stage send
  obtain ⟨finalMem, ended, finalHeld⟩ := finish postSend sendHeld
  let out := {Fragment.leave.run send.send.result with mem := finalMem}
  have abi : Returned s out := ⟨returned.live, returned.link, returned.stack, returned.rbx, returned.rbp,
    returned.r12, returned.r13, returned.r14, returned.r15⟩
  have pub : publication s out challenge := by
    apply entry.send_publication send
      (fun x h => send.queueInitial x (by rwa [entry.queue.capacity])) out
    intro x h
    exact finalHeld x (.inr (.inr (.inr h)))
  have stageIV : Scheduled p.base p.words env mask.nextTick mask.result
      (scalarEvents Fragment.iv.instructions mask.result) {Fragment.iv.run mask.result with mem := pi} := by
    have adjust (cpu : Cpu) : {cpu with mem := cpu.mem} = cpu := by cases cpu; rfl
    rw [adjust mask.result] at iv
    exact iv
  exact ⟨out, ⟨⟨mask, packet, send, pi, pic, piv, pm, pmc, pmm, postSendSetup, postSendCall, postSend, stageIV,
    callIV, copyIV, masked, callMasked, copyMasked, pre, call, ran, ended, finalHeld⟩⟩, abi, pub, ((mask.platform.chain packet.platform).chain send.platform).chain platform⟩

end Discv5.SendWhoareyou.X86_64
