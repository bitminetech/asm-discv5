import ImportedProofs.Secp256k1Verify.RISCV64.Reject
import ImportedProofs.Secp256k1Verify.RISCV64.Publish
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def startSignature : List Op := [reject, clearResult]

theorem start_signature_sites (base : Addr) :
    checkFragment (images base) .verify 0x50 [reject] = true ∧
    checkFragment (images base) .verify 0x54 [clearResult] = true := by
  change checkFragment (images 0) .verify 0x50 [reject] = true ∧
    checkFragment (images 0) .verify 0x54 [clearResult] = true
  decide +kernel

def accepted (t : CPU) : CPU := run startSignature t
def loadedR (t : CPU) : CPU := run (loadWords 19 0) (accepted t)

def rPrefixTrace (t : CPU) :=
  (observations [reject] t ++ observations [clearResult] (reject.step t)) ++
    observations (loadWords 19 0) (accepted t)

set_option linter.unusedSimpArgs false in
theorem clear_keeps (s : CPU) (r : Reg) (h : r ≠ 21#5) : (clearResult.step s).reg r = s.reg r := by
  by_cases zero : r = 0#5 <;>
    simp [clearResult, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      h, zero]
  exact (reg_zero s).symm

structure LoadedR (s t u : CPU) : Prop where
  pc : u.pc = s.pc + 0x17e#64
  stack : u.reg 2 = s.reg 2 - 944#64
  result : u.reg 21 = 0#64
  output : u.reg 20 = s.reg 13
  signature : u.reg 19 = s.reg 12
  digest : u.reg 18 = s.reg 11
  bound : u.reg 25 = s.pc + 0x1820#64
  memory : u.mem = t.mem
  scalar : comparisonWords u = digestWords t.mem (s.reg 12)

theorem Entry.read_r_stage {s t : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre t) (ret : LiftReturned s t)
    (goodKey : t.reg 10 = 0#64) :
    Replay (images s.pc) t (rPrefixTrace t) (loadedR t) ∧ LoadedR s t (loadedR t) := by
  let passed := reject.step t
  let clean := accepted t
  obtain ⟨bPC, bRegs, bMem⟩ := reject_effect t
  have branchPC : passed.pc = s.pc + 0x54#64 := by rw [show passed.pc = _ from bPC, goodKey, if_pos rfl, ret.pc, BitVec.add_assoc]; rfl
  have bReg (r : Reg) : passed.reg r = t.reg r :=
    congrArg (fun reg => (CPU.mk 0 reg t.mem).reg r) bRegs
  obtain ⟨cValue, cMem, cPC⟩ := clear_effect passed
  have keep (r : Reg) (h : r ≠ 21#5) : clean.reg r = t.reg r := (clear_keeps passed r h).trans (bReg r)
  have loc : clean.pc = s.pc + 0x56#64 := by
    rw [show clean.pc = _ from cPC, branchPC, BitVec.add_assoc]
    rfl
  have mem : clean.mem = t.mem := cMem.trans bMem
  have ptr : clean.reg 19 = s.reg 12 := (keep 19 (by decide)).trans ret.savedSignature
  have layout (r : Reg) (h₁ : r ≠ 0#5) (h₂ : 19#5 ≠ r) (h₃ : r ≠ 31#5) :
      AES128GHASH.RV64.LoadRegs r 19 31 := ⟨h₁, by decide, h₂, by decide, h₃⟩
  have read := coordinate_effect 19 0 clean (layout 17 (by decide) (by decide) (by decide))
    (layout 16 (by decide) (by decide) (by decide)) (layout 15 (by decide) (by decide) (by decide))
    (layout 14 (by decide) (by decide) (by decide))
  have r1 := wrapper_replay (start_signature_sites s.pc).1 ret.pc (first.keeps_code h.loaded)
    (first.keeps_exec (h.executable .verify)) (by constructor <;> trivial)
  have r2 := wrapper_replay (start_signature_sites s.pc).2 branchPC ((first.append r1).keeps_code h.loaded)
    ((first.append r1).keeps_exec (h.executable .verify)) (by constructor <;> trivial)
  have grants := load_coordinate_grants clean 19 0 (layout 17 (by decide) (by decide) (by decide))
    (layout 16 (by decide) (by decide) (by decide)) (layout 15 (by decide) (by decide) (by decide))
    (layout 14 (by decide) (by decide) (by decide)) (by
    intro j fits
    simp only [Nat.zero_add, ptr, mem]
    have region : (signature s).Contains (s.reg 12 + BitVec.ofNat 64 j) :=
      caller_region_contains_offset (signature s) h.signatureValid j (by change j < 64; omega)
    have allowed := h.signatureRead _ region
    exact first.keeps_access (.read (s.reg 12 + BitVec.ofNat 64 j) .byte) (by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using allowed))
  have r3 := wrapper_replay (show checkFragment (images s.pc) .verify 0x56 (loadWords 19 0) = true from scalar_load_sites.1) loc (((first.append r1).append r2).keeps_code h.loaded)
    (((first.append r1).append r2).keeps_exec (h.executable .verify)) grants
  have reg (r : Reg) (a : 14#5 ≠ r) (b : 15#5 ≠ r) (c : 16#5 ≠ r) (d : 17#5 ≠ r) (e : r ≠ 31#5) :
      (loadedR t).reg r = clean.reg r := coordinate_keeps _ _ _ _ a b c d e
  refine ⟨(r1.append r2).append r3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, read.memory.trans mem, ?_⟩
  · rw [show (loadedR t).pc = _ from read.pc, loc, BitVec.add_assoc]
    rfl
  · exact (reg 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep 2 (by decide)).trans ret.sp)
  · exact (reg 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cValue
  · exact (reg 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep 20 (by decide)).trans ret.savedOutput)
  · exact read.pointer.trans ptr
  · exact (reg 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep 18 (by decide)).trans ret.savedHash)
  · exact (reg 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep 25 (by decide)).trans ret.orderAddress)
  · rw [show comparisonWords (loadedR t) = _ from read.limbs, ptr, mem, BitVec.add_zero]

end Discv5.Imported.Secp256k1Verify.RISCV64
