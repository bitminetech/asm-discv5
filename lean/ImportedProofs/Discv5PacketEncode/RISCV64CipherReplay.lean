import ImportedProofs.Discv5PacketEncode.RISCV64CipherCertified
import ImportedProofs.Discv5PacketEncode.RISCV64CipherJump
import ImportedProofs.Discv5PacketEncode.RISCV64Views

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RegistersAgree readGpr)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Baseline (Region)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.PacketSeal.RISCV64 (LinuxReturn)

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

variable {s t : CPU} {m n : Machine} {p : Placement}

private theorem saved_slot (m : Machine) (j : Fin 13) :
    readGpr m (frameSlot j.val).register = savedGpr m j.val := by
  have h : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> change Option.map id _ = _ <;> simp <;> rfl

private theorem gpr2 (m : Machine) : readGpr m 2#5 = m.regs.get? .x2 := by
  change Option.map id (m.regs.get? .x2) = _
  simp

private theorem gpr10 (m : Machine) : readGpr m 10#5 = m.regs.get? .x10 := by
  change Option.map id (m.regs.get? .x10) = _
  simp

def translation (p : Placement) (held owned : Addr → Prop) : TranslatedMemory :=
  ⟨p.physical,held,owned⟩

structure CipherExit (p : Placement) (held : Addr → Prop) (stack output : Region)
    (link : Addr) (m n : Machine) : Prop where
  returns : n.regs.get? .PC = some link
  stackPointer : n.regs.get? .x2 = m.regs.get? .x2
  saved : ∀ j : Fin 13, savedGpr n j.val = savedGpr m j.val
  gp : readGpr n 3#5 = readGpr m 3#5
  tp : readGpr n 4#5 = readGpr m 4#5
  status : n.regs.get? .x10 = some 0#64
  frame : ∀ q, held q → ¬stack.Contains q → ¬output.Contains q →
    (view p n).byteAt q = (view p m).byteAt q

theorem cipher_exit {held owned : Addr → Prop} {stack output : Region} {link : Addr}
    (before : VirtualState (translation p held owned) m s)
    (after : VirtualState (translation p held owned) n t)
    (ret : LinuxReturn held stack output s t) (target : s.reg 1#5 = link) :
    CipherExit p held stack output link m n := by
  refine ⟨after.regs.pc.trans (congrArg some (ret.returns.trans target)),?_,?_,?_,?_,?_,?_⟩
  · rw [← gpr2,← gpr2,after.regs.gprs,before.regs.gprs,ret.stackPointer]
  · intro j
    rw [← saved_slot,← saved_slot,after.regs.gprs,before.regs.gprs,ret.saved]
  · rw [after.regs.gprs,before.regs.gprs,ret.reserved _ (.inl rfl)]
  · rw [after.regs.gprs,before.regs.gprs,ret.reserved _ (.inr rfl)]
  · rw [← gpr10,after.regs.gprs,ret.status]
  · intro q h offStack offOutput
    exact (after.ram q h).trans ((ret.frame q h offStack offOutput).trans (before.ram q h).symm)

end Discv5.PacketEncode.RISCV64
