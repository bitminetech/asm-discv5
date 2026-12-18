import Proofs.Discv5DeriveKeysRISCV64Borrow
import ImportedProofs.Discv5HKDFExtract.RISCV64
import ImportedProofs.Discv5HKDFExpand.RISCV64

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.RISCV64 (routineAddress)
open Crypto.HKDFSHA256.RISCV64 (extract expand extractCallee extractStack)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def hmacBase (layout : LinkLayout) (s : CPU) :=
  s.pc + (BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset)

variable {s u : CPU} {layout : LinkLayout} {secret : ByteArray}

theorem ExtractSite.address (e : ExtractSite layout s u secret) :
    u.pc = routineAddress (hmacBase layout s) extract := by
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, BitVec.sub_add_cancel]
  rfl

theorem ExpandSite.address (e : ExpandSite layout s u secret) :
    u.pc = routineAddress (hmacBase layout s) expand := by
  have delta : BitVec.ofInt 64 (expandOffset layout) =
      BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset +
        BitVec.ofInt 64 expand.offset := by cases layout <;> decide +kernel
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, ← delta]
  rfl

structure AtHMAC (base : Address) (s v : CPU) (secret : ByteArray) : Prop where
  pc : v.pc = routineAddress base Crypto.HMACSHA256.RISCV64.entry
  stack : v.reg 2 = frameSP s - 16#64
  link : v.reg 1 = routineAddress base extract + 8#64
  saltPtr : v.reg 10 = workspace s + 64#64
  pointPtr : v.reg 11 = workspace s
  scratchPtr : v.reg 12 = workspace s + 152#64
  prkPtr : v.reg 13 = workspace s + 312#64
  data : ExtractData v.mem (workspace s) (inputs s) secret
  outside : ∀ p, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p →
    v.mem.cells p = s.mem.cells p
  progress : AccessFrame s.mem v.mem

theorem ExtractSite.same (e : ExtractSite layout s u secret) (base p : Address)
    (separate : 8 ≤ (p - (frameSP s - 16#64)).toNat) :
    (extractCallee base u).mem.cells p = u.mem.cells p := by
  change (u.mem.write64 (u.reg 2 - 16#64) (u.reg 1)).cells p = _
  rw [e.stack, write64_cells_outside]
  exact separate

theorem ExtractSite.hmac (e : ExtractSite layout s u secret) (h : Layout s) (base : Address) :
    AtHMAC base s (extractCallee base u) secret := by
  have preserved : Retains u.mem (extractCallee base u).mem (workspace s) 0 752 := by
    apply Retains.ofOutside (by decide)
    intro p _ high
    apply e.same
    unfold workspace at high
    bv_omega
  have outside (p : Address) (away : ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p) :
      (extractCallee base u).mem.cells p = s.mem.cells p := by
    apply Eq.trans _ (e.outside p away)
    apply e.same
    have d := caller_outside_delta _ h.valid _ away
    change 2256 ≤ (p - (frameSP s - 1392#64)).toNat at d
    bv_omega
  have step : Forward u.mem (extractCallee base u).mem := (Forward.refl _).store _ _
  have gpr (j : Crypto.RISCV64.Reg) : (extractCallee base u).reg j =
      ((u.put 2 (u.reg 2 - 16#64)).put 1 (routineAddress base extract + 8#64)).reg j := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, e.data.keep preserved, outside,
    e.progress.trans (.ofForward step)⟩
  all_goals simp (config := {decide := true}) only [gpr, reg_put, ↓reduceIte]
  · exact congrArg (· - 16#64) e.stack
  · exact e.saltPtr
  · exact e.pointPtr
  · exact e.scratchPtr
  · exact e.prkPtr

end Discv5.DeriveKeys.RISCV64
