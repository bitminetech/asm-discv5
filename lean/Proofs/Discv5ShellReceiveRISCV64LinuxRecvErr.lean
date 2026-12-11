import Proofs.Discv5ShellReceiveRISCV64LinuxEndpoint

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)

theorem receiveError {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial trap : Machine} {original : Registers} {before state : RunState}
    {reply : ReceiveCompletion} {errno : UInt32} {writes : List (Fin packetCapacity × UInt8)}
    (entry : Entry place table socket deadline initial)
    (received : ReceiveExit place initial original trap before reply state) (receipt : ReceiveReceipt socket reply)
    (failure : reply.reply = .failed errno writes) :
    ∃ next, Reached place initial next (sitePC (pc initial) 81) ∧
      Arguments initial next.registers ∧ SavedFrame place initial next.machine original ∧
      next.registers .s4 = BitVec.ofNat 64 errno.toNat ∧ next.trace.length ≤ before.trace.length + 14 ∧
      next.effects = state.effects := by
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
  have status : s60.registers .a0 = -(BitVec.ofNat 64 errno.toNat) := by
    rw [e60.registers, e59.registers]
    exact received.value.trans (by unfold rawReceive; rw [failure])
  have boundary : s60.registers .t6 = 18446744073709547521#64 := by
    rw [e60.registers, e59.registers]
    rfl
  have valid := receipt.reply
  rw [failure] at valid
  have positive : 0 < errno.toNat := valid.1.1
  have upper : errno.toNat ≤ 4095 := valid.1.2
  have raw : (s60.registers .t6).toNat ≤ (s60.registers .a0).toNat := by
    rw [status, boundary, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : errno.toNat < 2^64)]
    change 18446744073709547521 ≤ (2^64 - errno.toNat) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have edge60 : nextPC base 60 s60.registers = sitePC base 80 := by
    change (if (s60.registers .t6).toNat ≤ (s60.registers .a0).toNat
      then base + 168#64 + 66#64 else base + 168#64 + 4#64) = base + 234#64
    rw [if_pos raw, BitVec.add_assoc]
    rfl
  obtain ⟨s80, e80⟩ := continueAt entry 60 e60.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge60
  have edge80 : nextPC base 80 s80.registers = sitePC base 81 := by
    change (base + 234#64) + 4#64 = base + 238#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨next, out⟩ := continueAt entry 80 e80.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge80
  refine ⟨next, out.reached, ?_, received.saved.sameMemory (out.memory.trans (e80.memory.trans
    (e60.memory.trans e59.memory))), ?_, ?_, out.effects.trans (e80.effects.trans (e60.effects.trans e59.effects))⟩
  · rw [out.registers, e80.registers, e60.registers, e59.registers]
    exact argsOfUnchanged received.arguments rfl rfl rfl rfl
  · rw [out.registers]
    change s80.registers .zero - s80.registers .a0 = _
    rw [(Option.some.inj (e80.reached.regs .zero)).symm, (congrFun e80.registers .a0).trans status]
    simp
  · rw [out.trace, e80.trace, e60.trace, e59.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have b := received.traceBound
    omega

end Discv5.ShellReceive.RISCV64.Linux
