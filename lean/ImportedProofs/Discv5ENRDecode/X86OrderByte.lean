import ImportedProofs.Discv5ENRDecode.X86OrderWidth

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

def indexed (src : GPR) : Ea := {base := some src, index := some .rcx}

def readKey (s : Cpu) (src : GPR) := s.mem.read (s.regs.get src + s.regs.get .rcx)

def keyOctet (s : Cpu) (dst src : GPR) (n : Nat) : Cpu :=
  {s with regs := s.regs.set dst ((readKey s src).zeroExtend 64)
          rip := s.rip + BitVec.ofNat 64 n}

set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem byte32 (m : Mem) (addr old : Val) :
    Value.writeView .d old (Value.zext .b (m.readSize .b addr)) = (m.read addr).zeroExtend 64 := by
  simp [Mem.readSize, Size.bytes, Mem.readN, Value.writeView, Value.zext, Value.trunc, Size.mask]
  generalize m.read addr = b
  revert b
  decide +kernel

theorem run_key_octet (a : Authority) (s : Cpu) (dst src : GPR) (n : Nat)
    (live : s.ms = none) (read : DataPermitted a ⟨false, s.regs.get src + s.regs.get .rcx, 1⟩) :
    Run a s [⟨.movx .zero .d .b dst (.mem (indexed src)), n⟩] (keyOctet s dst src n) := by
  refine ⟨⟨⟨[⟨false, s.regs.get src + s.regs.get .rcx, 1⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (indexed src).addr s (s.rip + BitVec.ofNat 64 n), 1⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [indexed, Ea.addr, Ea.offset, Scale.toVal]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_movx_memsrc _ _ _ _ _ live rfl]
    simp [keyOctet, readKey, indexed, Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem, byte32]

theorem byte_trunc (b : BitVec 8) : Value.trunc .d (b.zeroExtend 64) = b.zeroExtend 64 := by
  revert b
  decide +kernel

theorem cmp_byte_b (x y : BitVec 8) (f : Flags) :
    Cc.b.eval (Flags.sub .d (x.zeroExtend 64) (y.zeroExtend 64) f) = true ↔ x.toNat < y.toNat := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, byte_trunc]
  omega

theorem cmp_byte_a (x y : BitVec 8) (f : Flags) :
    Cc.a.eval (Flags.sub .d (x.zeroExtend 64) (y.zeroExtend 64) f) = true ↔ y.toNat < x.toNat := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult, Value.uval,
    Value.isZero, byte_trunc]
  have ne : Value.trunc .d (x.setWidth 64 - y.setWidth 64) = 0#64 ↔ x = y := by
    constructor
    · intro zero
      have low := congrArg (BitVec.setWidth 8) zero
      rw [Value.trunc, BitVec.setWidth_and] at low
      change (x.setWidth 64 - y.setWidth 64).setWidth 8 &&& 255#8 = 0#8 at low
      rw [show (255#8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes] at low
      bv_omega
    · rintro rfl
      rw [BitVec.sub_self]; rfl
  rw [ne, ← BitVec.toNat_inj]
  omega

end Discv5.ENRDecode.X86_64
