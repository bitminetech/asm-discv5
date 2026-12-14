import ImportedProofs.Discv5ENRDecode.X86PairBranch
import Proofs.Discv5RLPHeader

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.LogDistance (bitLength bitLengthUpTo bitLength_bound bitLength_zero_iff)
open Rlp.Reference (Record)

def headerBytes (width : Val) := if width.toNat ≤ 55 then 1 else 1 + (bitLength width + 7) / 8

def bitIndex (width : Val) : Val := BitVec.ofNat 64 (bitLength width - 1)

def highBit (t : Cpu) : Cpu :=
  let n := t.oracle.cursor
  {t with
    regs := t.regs.set .rax (bitIndex (t.regs.get .r9))
    flags := Flags.bitScan .q (t.regs.get .r9) (t.oracle.bits n) (t.oracle.bits (n+1))
      (t.oracle.bits (n+2)) (t.oracle.bits (n+3)) (t.oracle.bits (n+4)) t.flags
    oracle := {t.oracle with cursor := n + 5}, rip := t.rip + 4#64}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem scan_distance (x : Val) (ne : x ≠ 0#64) :
    Value.bitScanReverse .q x = bitLength x - 1 := by
  have count (n : Nat) : Value.clzN x n = n - bitLengthUpTo x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Value.clzN, bitLengthUpTo]
      have bound := bitLength_bound x n
      split <;> omega
  have bound : bitLength x ≤ 64 := bitLength_bound x 64
  have positive : bitLength x ≠ 0 := fun h => ne ((bitLength_zero_iff x).mp h)
  change 64 - 1 - Value.clzN (Value.trunc .q x) 64 = _
  rw [Value.trunc_q, count]
  change 64 - 1 - (64 - bitLength x) = _
  omega

theorem run_high_bit (t : Cpu) (live : t.ms = none) (ne : t.regs.get .r9 ≠ 0#64) :
    step Special.scan.operation.instr t = highBit t := by
  simp [Special.operation, Extra.instr, step, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.undefBit, Operand.locked,
    bitScanStep, Cpu.stopped, live, Cpu.getReg, bitcntEncodable, show (Size.q != Size.b) = true from rfl, Value.isZero, Value.trunc_q, ne,
    scan_distance, Value.writeView_q, highBit, bitIndex, Oracle.draw]

theorem header_long {x : Val} (big : 55 < x.toNat) :
    ((bitIndex x + 8#64) >>> 3) + 1#64 = BitVec.ofNat 64 (headerBytes x) := by
  have bound : bitLength x ≤ 64 := bitLength_bound x 64
  have pos : bitLength x ≠ 0 := fun h => by have := (bitLength_zero_iff x).mp h; subst x; contradiction
  apply BitVec.eq_of_toNat_eq
  rw [headerBytes, if_neg (Nat.not_le.mpr big), bitIndex, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change ((((bitLength x - 1) % 2^64 + 8) % 2^64 / 8 + 1) % 2^64) = (1 + (bitLength x + 7) / 8) % 2^64
  rw [Nat.mod_eq_of_lt (by omega : bitLength x - 1 < 2^64), Nat.mod_eq_of_lt (by omega : bitLength x - 1 + 8 < 2^64)]
  omega

end Discv5.ENRDecode.X86_64
