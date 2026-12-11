import Proofs.Discv5ShellReceiveRISCV64LinuxPad

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

def NativeReceive (place : Placement) (initial trap : Machine) (socket : Socket) : Prop :=
  let c := receiveCall place trap
  c.number = 207 ∧ c.descriptor = socket.descriptor.toBitVec ∧
  c.buffer = eventAddress initial 56 ∧ c.capacity = 1280 ∧
  c.flags = 64 ∧ c.sender = senderPointer initial ∧ c.lengthWord = senderLengthPointer initial ∧
  c.senderCapacity = 128

def DeliveryEffects {place : Placement} {initial : Machine} {socket : Socket} {outcome : WaitResult}
    (before after : RunState) : Delivery socket outcome → Prop
  | .idle _ => after.effects = before.effects
  | .receive reply _ => ∃ trap, NativeReceive place initial trap socket ∧
    after.effects = before.effects ++ [.receive (receiveCall place trap) reply]

theorem deliver {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before : RunState} {outcome : WaitResult}
    (entry : Entry place table socket deadline initial) (ready : WaitReady place initial original outcome before)
    (delivery : Delivery socket outcome) :
    ∃ after pre, EventPublished place initial original pre delivery.event after ∧
      after.trace.length ≤ before.trace.length + 92 ∧ DeliveryEffects (place := place) (initial := initial) before after delivery := by
  cases delivery with
  | idle errno =>
    obtain ⟨next, published⟩ := idlePublished entry ready.reached ready.arguments ready.saved ready.status
    have bound := published.traceBound
    exact ⟨next, before, published, by omega, published.effects⟩
  | receive completion receipt =>
    obtain ⟨trap, prepared⟩ := receiveReady entry ready
    have native : NativeReceive place initial trap.machine socket :=
      ⟨prepared.number, prepared.descriptor, prepared.buffer, prepared.capacity, prepared.flags,
        prepared.sender, prepared.length, prepared.senderCapacity⟩
    obtain ⟨after, received⟩ := receiveExit entry prepared completion
    cases h : completion.reply with
    | oversized packet =>
      have impossible := receipt.reply
      rw [h] at impossible
      exact False.elim (by have x := impossible.1; cases x)
    | failed errno writes =>
      obtain ⟨mid, reached, args, saved, word, bound, effects⟩ := receiveError entry received receipt h
      obtain ⟨done, idle⟩ := idlePublished entry reached args saved (errno := UInt64.ofNat errno.toNat) word
      have step := idle.traceBound
      refine ⟨done, mid, ?_, by omega, ⟨trap.machine, native, idle.effects.trans (effects.trans received.effects)⟩⟩
      simp only [Delivery.event, h, Discv5.ShellReceive.received]
      exact idle
    | transferred packet =>
      obtain ⟨atCall, call⟩ := endpointReady entry received h
      obtain ⟨returned, endpoint⟩ := endpointExit entry prepared.sender call receipt h
      have payload := endpointPayload entry prepared endpoint h
      obtain ⟨branch, reached, args, saved, unsupported, count, memory, effects, branchBound⟩ :=
        afterEndpointBranch entry endpoint
      have endpointBound := endpoint.traceBound
      by_cases supported : (Discv5.ShellEndpoint.reference packet.sender).1 ≠ 0
      · rw [if_neg supported] at reached
        let bytes := packet.bytes.take packetCapacity
        have fit : bytes.length ≤ packetCapacity := by simp only [bytes, List.length_take, Nat.min_le_left]
        have lengthWord : branch.registers .s5 = BitVec.ofNat 64 bytes.length := by rw [count, List.length_take]
        have senderAfter : SenderImage place initial branch.machine (Discv5.ShellEndpoint.reference packet.sender).2 :=
          SenderImage.transfer endpoint.output (fun _ _ => by rw [memory])
        have payloadAfter := payload.transfer (fun _ _ => by rw [memory])
        obtain ⟨start, hdr⟩ := datagramHeader entry reached args saved lengthWord fit senderAfter payloadAfter
        obtain ⟨done, published⟩ := datagramPublished entry fit hdr
        have bound := published.traceBound
        refine ⟨done, branch, ?_, by omega, ⟨trap.machine, native, published.effects.trans (effects.trans endpoint.effects)⟩⟩
        simp only [Delivery.event, h, Discv5.ShellReceive.received, if_neg supported]
        exact published
      · have unsupportedFamily : (Discv5.ShellEndpoint.reference packet.sender).1 = 0 := by
          exact Classical.byContradiction supported
        rw [if_pos unsupportedFamily] at reached
        obtain ⟨done, idle⟩ := idlePublished entry reached args saved (errno := 97) unsupported
        have bound := idle.traceBound
        refine ⟨done, branch, ?_, by omega, ⟨trap.machine, native, idle.effects.trans (effects.trans endpoint.effects)⟩⟩
        simp only [Delivery.event, h, Discv5.ShellReceive.received, if_pos unsupportedFamily]
        exact idle


def WaitPlan.nativeTail {socket : Socket} {deadline : UInt64} {first : ClockCompletion}
    {primary : PollCompletion} {result : WaitResult} : WaitPlan socket deadline first primary result → List NativeInput
  | .terminal _ => []
  | .confirm _ _ second _ _ => [.clock second]
  | .fallback _ _ second _ _ following _ => [.clock second, .poll following]

def Delivery.inputs {socket : Socket} {result : WaitResult} : Delivery socket result → List NativeInput
  | .idle _ => []
  | .receive reply _ => [.receive reply]

def Exchange.inputs {socket : Socket} {deadline : UInt64} (x : Exchange socket deadline) : List NativeInput :=
  [.clock x.first, .poll x.primary] ++ x.waits.nativeTail ++ x.delivery.inputs

theorem waitInputs {place : Placement} {initial trap : Machine} {state : RunState}
    {socket : Socket} {deadline : UInt64} {first : ClockCompletion} {primary : PollCompletion} {outcome : WaitResult}
    (plan : WaitPlan socket deadline first primary outcome)
    (effects : WaitEffects place initial trap state plan) :
    state.effects.map Effect.input = [.clock first, .poll primary] ++ plan.nativeTail := by
  cases plan with
  | terminal _ =>
    change state.effects = _ at effects
    rw [effects]
    rfl
  | confirm _ _ _ _ _ =>
    change state.effects = _ at effects
    rw [effects]
    rfl
  | fallback _ _ _ _ _ _ _ =>
    obtain ⟨_, _, record⟩ := effects
    rw [record]
    rfl

theorem deliveryInputs {place : Placement} {initial : Machine} {before after : RunState}
    {socket : Socket} {result : WaitResult} (delivery : Delivery socket result)
    (effects : DeliveryEffects (place := place) (initial := initial) before after delivery) :
    after.effects.map Effect.input = before.effects.map Effect.input ++ delivery.inputs := by
  cases delivery with
  | idle _ =>
    change after.effects = before.effects at effects
    simp [effects, Delivery.inputs]
  | receive _ _ =>
    obtain ⟨_, _, record⟩ := effects
    rw [record, List.map_append]
    rfl

structure VerifiedRun (place : Placement) (initial : Machine) (original : Registers) {socket : Socket}
    {deadline : UInt64} (exchange : Exchange socket deadline) (final : RunState) : Prop where
  ret : Reached place initial final (Discv5.ShellNow.LinuxRISCV64.link initial)
  restored : ∀ i : Fin 7, final.registers (savedRegister i) = original (savedRegister i)
  stack : final.registers .stack = Discv5.ShellNow.LinuxRISCV64.sp initial
  value : final.registers .a0 = 0
  image : EventImage place initial final.machine exchange.delivery.event
  traceBound : final.trace.length ≤ 206
  inputs : final.effects.map Effect.input = exchange.inputs
  native : ∃ before after trap,
    PollArguments place initial socket trap (some (timerWords (requestedMillis deadline exchange.first))) ∧
    WaitEffects place initial trap before exchange.waits ∧
    DeliveryEffects (place := place) (initial := initial) before after exchange.delivery ∧
    final.effects = after.effects

theorem verifiedRun {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    (original : Registers) (known : agrees initial original) (exchange : Exchange socket deadline) :
    ∃ final, VerifiedRun place initial original exchange final := by
  obtain ⟨before, waiting⟩ := waitWitness entry original known exchange
  obtain ⟨published, pre, event, bound, delivery⟩ := deliver entry waiting.ready exchange.delivery
  obtain ⟨final, ret⟩ := returned entry known event.reached event.stack event.saved
  obtain ⟨trap, arguments, wait⟩ := waiting.firstTrap
  refine ⟨final, ret.reached, ret.restored, ret.stack, ret.zero, event.image.sameMemory ret.memory, ?_, ?_,
    ⟨before, published, trap, arguments, wait, delivery, ret.effects⟩⟩
  · have b := ret.traceBound
    have c := waiting.ready.traceBound
    omega
  · rw [ret.effects, deliveryInputs exchange.delivery delivery, waitInputs exchange.waits wait]
    rfl

end Discv5.ShellReceive.RISCV64.Linux
