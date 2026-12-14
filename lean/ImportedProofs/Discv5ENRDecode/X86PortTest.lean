import ImportedProofs.Discv5ENRDecode.X86PortStore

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

def udpEmpty (s : Cpu) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get .r9) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := s.oracle.draw.2
    rip := if s.regs.get .r9 = 0 then s.rip + 15#64 else s.rip + 5#64}

def udpByte (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .b (s.mem.readSize .b (s.regs.get .r8)) 0 s.flags
    rip := if s.mem.read (s.regs.get .r8) = 0 then s.rip + 196#64 else s.rip + 10#64}

theorem run_udpEmpty (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 15#64) = true) : Run a s Block.at685.ops (udpEmpty s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 2#64 + 10#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [udpEmpty, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc, Oracle.draw]

theorem run_udpByte (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get .r8, 1⟩)
    (target : canonical (s.rip + 196#64) = true) : Run a s Block.at690.ops (udpByte s) := by
  refine ⟨⟨⟨[⟨false, s.regs.get .r8, 1⟩], ?_, by simpa using read⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .r8 0).addr s (s.rip + 4#64), 1⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [address_at]
  · simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_mem_imm _ _ _ live rfl, step_jcc _ _ (by exact live) (by
      intro _
      change canonical (s.rip + 4#64 + 6#64 + 186#64) = true
      simp only [BitVec.add_assoc]; exact target)]
    have addr : ({base := some .r8} : Ea).addr s (s.rip + 4#64) = s.regs.get .r8 := by
      simp [Ea.addr, Ea.offset]
    simp only [udpByte, addr, byte_zero, BitVec.add_assoc]
    rfl

def udp6Empty (s : Cpu) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get .r9) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := s.oracle.draw.2
    rip := if s.regs.get .r9 = 0 then s.rip + 11#64 else s.rip + 5#64}

def udp6Byte (s : Cpu) : Cpu :=
  {s with
    flags := Flags.sub .b (s.mem.readSize .b (s.regs.get .r8)) 0 s.flags
    rip := if s.mem.read (s.regs.get .r8) = 0 then s.rip + 89#64 else s.rip + 6#64}

theorem run_udp6Empty (a : Authority) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 11#64) = true) : Run a s Block.at792.ops (udp6Empty s) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg _ _ _ live, step_jcc _ _ (by exact live) (by
    intro _
    change canonical (s.rip + 3#64 + 2#64 + 6#64) = true
    simp only [BitVec.add_assoc]; exact target)]
  simp [udp6Empty, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc_q, BitVec.add_assoc, Oracle.draw]

theorem run_udp6Byte (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get .r8, 1⟩)
    (target : canonical (s.rip + 89#64) = true) : Run a s Block.at797.ops (udp6Byte s) := by
  refine ⟨⟨⟨[⟨false, s.regs.get .r8, 1⟩], ?_, by simpa using read⟩, ⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .r8 0).addr s (s.rip + 4#64), 1⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [address_at]
  · simp only [Block.ops, execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_mem_imm _ _ _ live rfl, step_jcc _ _ (by exact live) (by
      intro _
      change canonical (s.rip + 4#64 + 2#64 + 83#64) = true
      simp only [BitVec.add_assoc]; exact target)]
    have addr : ({base := some .r8} : Ea).addr s (s.rip + 4#64) = s.regs.get .r8 := by
      simp [Ea.addr, Ea.offset]
    simp only [udp6Byte, addr, byte_zero, BitVec.add_assoc]
    rfl


end Discv5.ENRDecode.X86_64
