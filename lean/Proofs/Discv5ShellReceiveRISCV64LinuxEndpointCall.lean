import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointGeometry

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

set_option maxRecDepth 15000

structure EndpointReady (place : Placement) (initial : Machine) (original : Registers)
    (trap : Machine) (before : RunState) (reply : ReceiveCompletion) (packet : Datagram) (state : RunState) : Prop where
  reached : Reached place initial state (endpointBase (pc initial))
  arguments : Arguments initial state.registers
  source : state.registers .a0 = senderPointer initial
  target : state.registers .a1 = endpointPointer initial
  saved : SavedFrame place initial state.machine original
  count : state.registers .s5 = BitVec.ofNat 64 (min packetCapacity packet.bytes.length)
  returnPC : link state.machine = sitePC (pc initial) 65
  memory : state.machine.mem = receiveMemory place trap reply
  traceBound : state.trace.length ≤ before.trace.length + 17
  effects : state.effects = before.effects ++ [.receive (receiveCall place trap) reply]

private theorem sixty (base : Address) (rf : Registers)
    (raw : (rf .a0).toNat < (rf .t6).toNat) :
    nextPC base 60 rf = sitePC base 61 := by
  change (if (rf .t6).toNat ≤ (rf .a0).toNat
    then base + 168#64 + 66#64 else base + 168#64 + 4#64) = base + 172#64
  rw [if_neg (by omega), BitVec.add_assoc]
  rfl

theorem endpointReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial trap : Machine} {original : Registers} {before state : RunState}
    {reply : ReceiveCompletion} {packet : Datagram} (entry : Entry place table socket deadline initial)
    (received : ReceiveExit place initial original trap before reply state) (transferred : reply.reply = .transferred packet) :
    ∃ next, EndpointReady place initial original trap before reply packet next := by
  let base := pc initial
  have edge58 : nextPC base 58 state.registers = sitePC base 59 := by
    change (base + 164#64) + 2#64 = base + 166#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s59, e59⟩ := continueAt entry 58 received.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge58
  have edge59 : nextPC base 59 s59.registers = sitePC base 60 := by
    change (base + 166#64) + 2#64 = base + 168#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s60, e60⟩ := continueAt entry 59 e59.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge59
  have count : s60.registers .a0 = BitVec.ofNat 64 (min packetCapacity packet.bytes.length) := by
    rw [e60.registers, e59.registers]
    exact received.value.trans (by unfold rawReceive; rw [transferred])
  have boundary : s60.registers .t6 = 18446744073709547521#64 := by
    rw [e60.registers, e59.registers]
    rfl
  have raw : (s60.registers .a0).toNat < (s60.registers .t6).toNat := by
    rw [count, boundary, BitVec.toNat_ofNat]
    have limit : min packetCapacity packet.bytes.length ≤ 1280 := Nat.min_le_left ..
    change (min packetCapacity packet.bytes.length) % 2^64 < 18446744073709547521
    omega
  obtain ⟨s61, e61⟩ := continueAt entry 60 e60.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) (sixty base _ raw)
  have edge61 : nextPC base 61 s61.registers = sitePC base 62 := by
    change (base + 172#64) + 2#64 = base + 174#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s62, e62⟩ := continueAt entry 61 e61.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge61
  have edge62 : nextPC base 62 s62.registers = sitePC base 63 := by
    change (base + 174#64) + 2#64 = base + 176#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s63, e63⟩ := continueAt entry 62 e62.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge62
  have edge63 : nextPC base 63 s63.registers = sitePC base 64 := by
    change (base + 176#64) + 4#64 = base + 180#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s64, e64⟩ := continueAt entry 63 e63.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge63
  have edge64 : nextPC base 64 s64.registers = endpointBase base := by
    change (base + 180#64) + (-900#64) = base - 720#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨sOut, eOut⟩ := continueAt entry 64 e64.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge64
  have memory : sOut.machine.mem = state.machine.mem :=
    eOut.memory.trans (e64.memory.trans (e63.memory.trans (e62.memory.trans
      (e61.memory.trans (e60.memory.trans e59.memory)))))
  have returnPC : link sOut.machine = sitePC base 65 := by
    have written := eOut.reached.regs .ra
    change sOut.machine.regs.get? .x1 = _ at written
    rw [link, written, Option.getD_some, eOut.registers]
    change (base + 180#64) + 4#64 = base + 184#64
    rw [BitVec.add_assoc]
    rfl
  refine ⟨sOut, eOut.reached, ?_, ?_, ?_, received.saved.sameMemory memory, ?_, returnPC,
    memory.trans received.memory, ?_, ?_⟩
  · rw [eOut.registers, e64.registers, e63.registers, e62.registers, e61.registers, e60.registers, e59.registers]
    exact argsOfUnchanged received.arguments rfl rfl rfl rfl
  · rw [eOut.registers, e64.registers, e63.registers]
    change s62.registers .stack + 64#64 = _
    rw [show s62.registers .stack = wrapperStack initial by
      rw [e62.registers, e61.registers, e60.registers, e59.registers]; exact received.arguments.stack, frameOffset]
    rfl
  · rw [eOut.registers, e64.registers]
    change s63.registers .s3 + 16#64 = _
    rw [show s63.registers .s3 = (eventStorage initial).base by
      rw [e63.registers, e62.registers, e61.registers, e60.registers, e59.registers]; exact received.arguments.event]
    rfl
  · rw [eOut.registers, e64.registers, e63.registers, e62.registers, e61.registers]
    change s60.registers .zero + s60.registers .a0 = _
    rw [(Option.some.inj (e60.reached.regs .zero)).symm, BitVec.zero_add, count]
  · rw [eOut.trace, e64.trace, e63.trace, e62.trace, e61.trace, e60.trace, e59.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have b := received.traceBound
    omega
  · rw [eOut.effects, e64.effects, e63.effects, e62.effects, e61.effects, e60.effects, e59.effects]
    exact received.effects

end Discv5.ShellReceive.RISCV64.Linux
