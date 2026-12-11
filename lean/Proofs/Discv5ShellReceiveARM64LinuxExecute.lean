import Proofs.Discv5ShellReceiveARM64LinuxDeliveryEndpoint

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem native_sender {s t u : State} (c : ReceiveCompletion)
    (same : u.mem = c.memory t) (input : (atEndpoint s u).readReg64 .x0 = t.readReg64 (.gpr 4)) :
    Discv5.ShellEndpoint.ARM64.fields .linux (atEndpoint s u) = ReceivedSockaddr t c := by
  unfold Discv5.ShellEndpoint.ARM64.fields ReceivedSockaddr
  have family : Discv5.ShellEndpoint.ARM64.familyTag .linux (atEndpoint s u) =
      Discv5.ShellEndpoint.ARM64.familyTag .linux ((t.setMem (c.memory t)).writeReg64 .x0
        (t.readReg64 (.gpr 4))) := by
    unfold Discv5.ShellEndpoint.ARM64.familyTag Discv5.ShellEndpoint.ARM64.family
    change _ = _
    simp only [Discv5.ShellEndpoint.ARM64.input, input]
    change _ = _
    rw [show (atEndpoint s u).mem = u.mem from rfl, same]
    rfl
  simp only [family, Discv5.ShellEndpoint.ARM64.input, input,
    show (atEndpoint s u).mem = u.mem from rfl, same]
  rfl

theorem recv_success {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 54) (c : ReceiveCompletion) (dg : Datagram) (success : c.reply = .transferred dg)
    (trap : State)
    (sender : ReceiveReceipt socket c)
    (result : t.readReg64 .x0 = c.result) (memory : t.mem = c.memory trap)
    (source : trap.readReg64 (.gpr 4) = localBase s + 64)
    (payload : ∀ i : Fin (dg.bytes.take packetCapacity).length,
      t.mem.read8 (padAddress s (56 + i.val)) = (dg.bytes.take packetCapacity)[i].toBitVec) :
    ∃ trace u, Replay s t trace [] u ∧ trace.length ≤ 79 ∧
      Frame s u ∧ ReturnedABI s u ∧
      EventImage s u (received .linux ⟨socket, packetCapacity, senderCapacity⟩ (.transferred dg)) := by
  have bytes := List.length_take_le packetCapacity dg.bytes
  have len : t.readReg64 .x0 = BitVec.ofNat 64 (dg.bytes.take packetCapacity).length := by
    rw [result, ReceiveCompletion.result, success, List.length_take]
  have carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = false := by
    rw [len]
    exact errno_clear bytes
  obtain ⟨front, route, two, at56⟩ := dispatch_receive e start false carry
  let mid := receiveRoute s t false
  have size : (mid.readReg64 .x0).toNat = (dg.bytes.take packetCapacity).length := by
    change (t.readReg64 .x0).toNat = _
    rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bytes (by decide))]
  have input : (atEndpoint s mid).readReg64 .x0 = trap.readReg64 (.gpr 4) := by
    change t.sp + 64 = _
    rw [start.stack, source]
  have same : mid.mem = c.memory trap := memory
  have actualSender : Discv5.ShellEndpoint.ARM64.fields .linux (atEndpoint s mid) = ReceivedSockaddr trap c :=
    native_sender (s := s) (t := trap) (u := mid) c same input
  have normalized : Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.ARM64.fields .linux (atEndpoint s mid)) =
      Discv5.ShellEndpoint.reference dg.sender :=
    (congrArg Discv5.ShellEndpoint.reference actualSender).trans (sender.sender trap dg success)
  have data (i : Fin (dg.bytes.take packetCapacity).length) :
      mid.mem.read8 (padAddress s (56 + i.val)) = (dg.bytes.take packetCapacity)[i].toBitVec := payload i
  obtain ⟨back, u, finished, bound, safe, abi, event⟩ := endpoint_delivery e (t := mid) at56 dg size normalized data
  exact ⟨front ++ back, u, route.append finished, by simp only [List.length_append, two]; omega, safe, abi, event⟩

theorem delivery_plan {table socket deadline s t result} (e : Entry table socket deadline s)
    (start : Cursor s t result.slot) (regs : result.Regs t) (plan : Delivery socket result) :
    ∃ trace effects u, Replay s t trace effects u ∧
      trace.length ≤ 89 ∧ Frame s u ∧ ReturnedABI s u ∧ EventImage s u plan.event ∧
      effects.map Effect.receipt = plan.receipts := by
  cases plan with
  | idle errno =>
    obtain ⟨trace, run, bound, stable, abi⟩ :=
      idle_return e start.frame start.saved start.running start.stack start.eventAddr start.position
    exact ⟨_, [], _, run, by omega, stable, abi, idle_image start.eventAddr errno regs, rfl⟩
  | receive c receipt =>
    obtain ⟨front, transfer, ten, after, _⟩ := receive_call_return e start c
    let trap := readyReceive socket t
    let mid := returnedFromReceive socket t c
    cases actual : c.reply with
    | oversized dg =>
      have valid := receipt.reply
      rw [actual] at valid
      cases valid.1
    | failed errno writes =>
      have valid : validError .linux errno := by
        have os := receipt.reply
        rw [actual] at os
        exact os.1
      have raw : mid.readReg64 .x0 = -(BitVec.ofNat 64 errno.toNat) := by
        change c.result = _
        rw [ReceiveCompletion.result, actual]
      obtain ⟨back, u, finished, bound, frame, abi, event⟩ := recv_failed e after errno valid raw
      refine ⟨_, _, u, transfer.append finished, ?_, frame, abi, ?_, rfl⟩
      · simp only [List.length_append, ten]
        omega
      · simpa only [Delivery.event, actual, received] using event
    | transferred dg =>
      have buffer : trap.readReg64 .x1 = (eventStorage s).base + (56 : Address) :=
        congrArg (fun a : Address => a + 56) start.eventAddr
      have sender : trap.readReg64 (.gpr 4) = localBase s + (64 : Address) :=
        congrArg (fun a : Address => a + 64) start.stack
      have lengthWord : trap.readReg64 (.gpr 5) = localBase s + (192 : Address) :=
        congrArg (fun a : Address => a + 192) start.stack
      obtain ⟨back, u, finished, bound, frame, abi, event⟩ := recv_success e after c dg actual trap receipt
        rfl rfl sender (received_payload e c dg actual buffer sender lengthWord)
      refine ⟨_, _, u, transfer.append finished, ?_, frame, abi, ?_, rfl⟩
      · simp only [List.length_append, ten]
        omega
      · simpa only [Delivery.event, actual] using event

theorem execute_exchange {table socket deadline s} (e : Entry table socket deadline s)
    (native : Exchange socket deadline) :
    ∃ trace effects u, Finished s u trace effects ∧ native.Accepts effects ∧ trace.length ≤ 183 ∧
      Frame s u ∧ ReturnedABI s u ∧ EventImage s u native.delivery.event := by
  obtain ⟨pre, effectsPre, mid, waits, boundPre, cursor, regs, receiptsPre⟩ :=
    wait_plan e native.first native.primary native.finite native.waits
  obtain ⟨post, effectsPost, u, delivers, boundPost, frame, abi, image, receiptsPost⟩ :=
    delivery_plan e cursor regs native.delivery
  refine ⟨_, _, u, ⟨waits.append delivers, abi.resumed⟩, ?_, ?_, frame, abi, image⟩
  · simp only [Exchange.Accepts, List.map_append, receiptsPre, receiptsPost]
  · simp only [List.length_append]
    omega

end Discv5.ShellReceive.ARM64.Linux
