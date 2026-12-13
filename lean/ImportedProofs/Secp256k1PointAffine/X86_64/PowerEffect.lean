import ImportedProofs.Secp256k1PointAffine.X86_64.PowerReplay

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority KeepsBorrowed)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (destination initialModulus initialBase initialExp returnSlot Invocation)
open Crypto.X86_64 (savedReg)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open Crypto.X86_64 (read64_write64)

attribute [local irreducible] powerEntry Invocation.returned

theorem inverse_value {base : Val} (c : Invocation base) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue (initialModulus c.cpu) (initialBase c.cpu) (initialExp c.cpu) := by
  have mBound : initialModulus c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have zBound : initialBase c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have eBound : initialExp c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have inverseBound : Crypto.P256.ModPow.referenceValue (initialModulus c.cpu)
      (initialBase c.cpu) (initialExp c.cpu) < 256 ^ 32 :=
    (Nat.mod_lt _ c.modulo.positive).trans mBound
  have resultBound : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs c.returned.mem (destination c.cpu).base).value_lt
  have bytes := congrArg ofLE (c.final_bytes (m := c.returned.mem) (fun _ _ => rfl))
  change ofLE (toLE 32 (readLimbs c.returned.mem (destination c.cpu).base).value) =
    ofLE (Crypto.P256.ModPow.referenceBytes (toLE 32 (initialModulus c.cpu))
      (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExp c.cpu))) at bytes
  simpa only [Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt zBound, Nat.mod_eq_of_lt eBound,
    Nat.mod_eq_of_lt resultBound, Nat.mod_eq_of_lt inverseBound] using bytes

theorem power_return_word {s : Cpu} (entered : PowerEntered s (powerEntry s)) :
    (powerEntry s).mem.readSize .q (returnSlot (powerEntry s)).base = s.rip + 0x55#64 := by
  change (powerEntry s).mem.readSize .q ((powerEntry s).regs.get .rsp) = _
  rw [entered.memory, entered.stack]
  exact read64_write64 _ _ _

structure PowerReturned (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 0x55#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  xy : t.regs.get .rbx = s.regs.get .rdi
  point : t.regs.get .rbp = s.regs.get .rsi
  table : t.regs.get .r15 = s.rip + 0x628#64
  inverse : (readLimbs t.mem (s.regs.get .rsp - 120#64)).value =
    Crypto.P256.ModPow.referenceValue (initialModulus (powerEntry s)) (initialBase (powerEntry s))
      (initialExp (powerEntry s))
  live : t.ms = none

theorem power_return_effect {s : Cpu} {a : Authority}
    (h : PowerAdmission (powBase s.rip) (powerEntry s) a)
    (entered : PowerEntered s (powerEntry s)) : PowerReturned s h.invocation.returned := by
  let c := h.invocation
  have reg (i : Fin 6) : c.returned.regs.get (savedReg i) = (powerEntry s).regs.get (savedReg i) :=
    c.final_saved i
  constructor
  · exact c.final_pc.trans (power_return_word entered)
  · rw [c.final_stack]
    change (powerEntry s).regs.get .rsp + 8#64 = _
    rw [entered.stack]
    bv_omega
  · exact (reg 0).trans entered.xy
  · exact (reg 1).trans entered.point
  · exact (reg 5).trans entered.table
  · have result := inverse_value c
    change (readLimbs c.returned.mem ((powerEntry s).regs.get .rdi)).value = _ at result
    rw [entered.destination] at result
    exact result
  · exact c.returns.live

end Discv5.Imported.Secp256k1PointAffine.X86_64
