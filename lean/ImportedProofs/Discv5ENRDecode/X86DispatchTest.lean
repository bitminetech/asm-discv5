import ImportedProofs.Discv5ENRDecode.X86DispatchRead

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

def comparedName (s : Cpu) (sz : Size) (reg : GPR) (disp : Val) (n : Nat) : Cpu :=
  {s with
    flags := Flags.sub sz (s.getReg sz reg) (s.mem.readSize sz (s.regs.get .r11 + disp)) s.flags
    rip := s.rip + BitVec.ofNat 64 n}

def nameTest (t : Cpu) (sz : Size) (reg : GPR) (disp : Val) (len : Nat) (delta : Val) (n : Nat) :=
  jumped (comparedName t sz reg disp len) .ne delta n

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem run_name_test (a : Authority) (t : Cpu) (sz : Size) (reg : GPR) (disp : Val) (len : Nat)
    (delta : Val) (n : Nat) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get .r11 + disp, sz.bytes⟩)
    (target : canonical (t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 n + delta) = true) :
    Run a t [⟨.bin .cmp sz (.reg reg) (.mem (baseAddress .r11 disp)), len⟩, ⟨.jcc .ne delta, n⟩]
      (nameTest t sz reg disp len delta n) := by
  have test : Run a t [⟨.bin .cmp sz (.reg reg) (.mem (baseAddress .r11 disp)), len⟩]
      (comparedName t sz reg disp len) := by
    refine ⟨⟨⟨[⟨false, t.regs.get .r11 + disp, sz.bytes⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
    · change some [(⟨false, (baseAddress .r11 disp).addr t (t.rip + BitVec.ofNat 64 len), sz.bytes⟩ :
        Crypto.ARM64.Imported.DataAccess)] = _
      rw [address_at]
    · simp only [execute, List.foldl_cons, List.foldl_nil]
      simp [comparedName, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Operand.locked, Cpu.readOperand, Cpu.readMem, Cpu.setRip, Cpu.setFlags, address_at, show (baseAddress .r11 disp).lock = false from rfl]
  exact test.append (run_jcc _ _ .ne delta n test.live target)

def matchesName (sz : Size) (v : Val) (j : Nat) :=
  Value.isZero sz (Flags.subResult sz (Value.trunc sz v) (nameWord j sz))

theorem name_decision {base : Val} {t : Cpu} (img : loaded nameImage (namePtr base) t)
    (ptr : t.regs.get .r11 = namePtr base) (sz : Size) (reg : GPR) (j len : Nat)
    (delta : Val) (n : Nat) (fit : j + sz.bytes ≤ keyTable.length) :
    (nameTest t sz reg (BitVec.ofNat 64 j) len delta n).rip =
      if matchesName sz (t.regs.get reg) j then t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 n
      else t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 n + delta := by
  simp [nameTest, jumped, comparedName, ptr, name_read img _ _ fit, Cc.eval,
    Flags.sub, Flags.fromResult, matchesName, Cpu.getReg]
  split <;> simp_all

end Discv5.ENRDecode.X86_64
