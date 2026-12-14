import ImportedProofs.Discv5ENRDecode.X86SequenceWidth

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

def emptyTest (s : Cpu) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get .rsi) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := s.oracle.draw.2
    rip := if s.regs.get .rsi = 0 then s.rip + 14#64 else s.rip + 5#64}

def byteTest (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi)) 0 s.flags
    rip := if s.mem.read (s.regs.get .rdi) = 0 then s.rip + 916#64 else s.rip + 9#64}

theorem run_emptyTest (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 14#64) = true) : Run a s Block.at237.ops (emptyTest s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 2#64 + 9#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [emptyTest, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc, Oracle.draw]

theorem byte_zero (m : Mem) (p : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .b (m.readSize .b p) (Value.trunc .b 0) f) = true ↔ m.read p = 0 := by
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, Mem.readSize, Size.bytes, Mem.readN]
  generalize m.read p = b
  revert b
  decide +kernel

theorem run_byteTest (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get .rdi, 1⟩)
    (target : canonical (s.rip + 916#64) = true) : Run a s Block.at242.ops (byteTest s) := by
  refine ⟨⟨⟨[⟨false, s.regs.get .rdi, 1⟩], ?_, by simpa using read⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .rdi 0).addr s (s.rip + 3#64), 1⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [address_at]
  · simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_mem_imm _ _ _ live rfl, step_jcc _ _ (by exact live) (by
      intro _
      change canonical (s.rip + 3#64 + 6#64 + 907#64) = true
      simp only [BitVec.add_assoc]; exact target)]
    have addr : ({base := some .rdi} : Ea).addr s (s.rip + 3#64) = s.regs.get .rdi := by
      simp [Ea.addr, Ea.offset]
    simp only [byteTest, addr, byte_zero, BitVec.add_assoc]
    rfl

end Discv5.ENRDecode.X86_64
