import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay
import Proofs.P256ModPow.RISCVCallPath

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64 (aes_call_effect)
open Crypto.P256.ModPow.RISCV64 (run)

def powerEntry (s : CPU) : CPU := powerCall.step (entryState s)

structure PowerEntered (s t : CPU) : Prop where
  pc : t.pc = powBase s.pc
  link : t.reg 1 = s.pc + 0x46#64
  stack : t.reg 2 = s.reg 2 - 176#64
  xy : t.reg 9 = s.reg 10
  point : t.reg 18 = s.reg 11
  table : t.reg 27 = s.pc + 0x7a8#64
  destination : t.reg 10 = s.reg 2 - 176#64
  z : t.reg 11 = s.reg 11 + 64#64
  exponent : t.reg 12 = s.pc + 0x8f8#64
  modulus : t.reg 13 = s.pc + 0x7a8#64
  memory : t.mem = (entryState s).mem

theorem put_keeps (s : CPU) (r q : Reg) (v : Addr) (distinct : r ≠ q) :
    (s.put q v).reg r = s.reg r := by
  have unequal : q.toNat ≠ r.toNat := fun eq => distinct (BitVec.eq_of_toNat_eq eq.symm)
  simp [CPU.reg, CPU.put, unequal]

theorem put_reads (s : CPU) (r : Reg) (v : Addr) (nonzero : r ≠ 0#5) : (s.put r v).reg r = v := by
  simp [CPU.reg, CPU.put, nonzero]

private def jumpToPower (u : CPU) : CPU :=
  {u.put 1 (u.pc + 4#64) with pc := u.pc + 0x5e#64}

private theorem power_jump (s : CPU) : powerEntry s = jumpToPower (entryState s) := rfl

private theorem jump_pc (u : CPU) : (jumpToPower u).pc = u.pc + 0x5e#64 := rfl
private theorem jump_mem (u : CPU) : (jumpToPower u).mem = u.mem := rfl
private theorem jump_link (u : CPU) : (jumpToPower u).reg 1 = u.pc + 4#64 :=
  put_reads u 1 _ (by decide)
private theorem jump_keep (u : CPU) (r : Reg) (distinct : r ≠ 1#5) :
    (jumpToPower u).reg r = u.reg r :=
  put_keeps u r 1 _ distinct

attribute [local irreducible] entryState jumpToPower

theorem power_entry (s : CPU) : PowerEntered s (powerEntry s) := by
  have p := entry_effect s
  rw [power_jump]
  refine ⟨?_, ?_, (jump_keep _ 2 (by decide)).trans p.stack,
    (jump_keep _ 9 (by decide)).trans p.xy, (jump_keep _ 18 (by decide)).trans p.point,
    (jump_keep _ 27 (by decide)).trans p.table, (jump_keep _ 10 (by decide)).trans p.destination,
    (jump_keep _ 11 (by decide)).trans p.z, (jump_keep _ 12 (by decide)).trans p.exponent,
    (jump_keep _ 13 (by decide)).trans p.modulus, jump_mem _⟩
  · rw [jump_pc, p.pc, powBase, BitVec.add_assoc]
    rfl
  · rw [jump_link, p.pc, BitVec.add_assoc]
    rfl

theorem power_entry_run (s : CPU) : execute (entry ++ [powerCall]) s = powerEntry s := by
  change run (entry ++ [powerCall]) s = _
  rw [show run (entry ++ [powerCall]) s = run [powerCall] (run entry s) from List.foldl_append]
  unfold powerEntry entryState
  rfl

end Discv5.Imported.Secp256k1PointAffine.RISCV64
