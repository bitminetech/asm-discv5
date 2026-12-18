import Proofs.Discv5DeriveKeysX86_64Borrow
import ImportedProofs.Discv5HKDFExtract.X86_64
import ImportedProofs.Discv5HKDFExpand.X86_64

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.X86_64 (routineAddress)
open Crypto.HKDFSHA256.X86_64 (extract expand extractCallee enterStack enterStack_live enterStack_df enterStack_rsp)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def hmacBase (layout : LinkLayout) (s : Cpu) :=
  s.rip + (BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset)

variable {s u : Cpu} {layout : LinkLayout} {secret : ByteArray}

theorem ExtractSite.address (e : ExtractSite layout s u secret) :
    u.rip = routineAddress (hmacBase layout s) extract := by
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, BitVec.sub_add_cancel]
  rfl

theorem ExpandSite.address (e : ExpandSite layout s u secret) :
    u.rip = routineAddress (hmacBase layout s) expand := by
  have delta : BitVec.ofInt 64 (expandOffset layout) =
      BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset +
        BitVec.ofInt 64 expand.offset := by cases layout <;> decide +kernel
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, ← delta]
  rfl

structure AtHMAC (base : Address) (s v : Cpu) (secret : ByteArray) : Prop where
  pc : v.rip = routineAddress base Crypto.HMACSHA256.X86_64.entry
  stack : v.regs.get .rsp = frameSP s - 24#64
  link : returnPC v = routineAddress base extract + 9#64
  saltPtr : v.regs.get .rdi = workspace s + 64#64
  pointPtr : v.regs.get .rsi = workspace s
  scratchPtr : v.regs.get .rdx = workspace s + 152#64
  prkPtr : v.regs.get .rcx = workspace s + 312#64
  data : ExtractData (byteView v.mem) (workspace s) (inputs s) secret
  outside : ∀ p, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p →
    (byteView v.mem).cells p = (byteView s.mem).cells p
  live : v.ms = none
  direction : v.flags.df = false

theorem enter_regs (u : Cpu) (live : u.ms = none) :
    (enterStack u).mem = u.mem ∧
      ∀ reg : GPR, reg ≠ .rsp → (enterStack u).regs.get reg = u.regs.get reg := by
  simp only [enterStack, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView]
  refine ⟨rfl, ?_⟩
  intro reg other
  exact Regs.get_set_ne _ _ _ _ other.symm

theorem calleeMem (base : Address) (u : Cpu) (live : u.ms = none) :
    (extractCallee base u).mem = u.mem.writeSize .q (u.regs.get .rsp - 16#64)
      (routineAddress base extract + 9#64) := by
  change (enterStack u).mem.writeSize .q ((enterStack u).regs.get .rsp - 8#64) _ = _
  rw [(enter_regs u live).1, enterStack_rsp u live, BitVec.sub_sub]
  rfl

theorem ExtractSite.same (e : ExtractSite layout s u secret) (base p : Address)
    (separate : 8 ≤ (p - (frameSP s - 24#64)).toNat) :
    (byteView (extractCallee base u).mem).cells p = (byteView u.mem).cells p := by
  rw [calleeMem base u e.live, byteView_write64, e.stack, BitVec.sub_sub, write64_cells_outside]
  exact separate

theorem ExtractSite.hmac (e : ExtractSite layout s u secret) (h : Layout s) (base : Address) :
    AtHMAC base s (extractCallee base u) secret := by
  have preserved : Retains (byteView u.mem) (byteView (extractCallee base u).mem) (workspace s) 0 752 := by
    apply Retains.ofOutside (by decide)
    intro p _ high
    apply e.same
    unfold workspace at high
    bv_omega
  have outside (p : Address) (away : ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p) :
      (byteView (extractCallee base u).mem).cells p = (byteView s.mem).cells p := by
    apply Eq.trans _ (e.outside p away)
    apply e.same
    have d := caller_outside_delta _ h.valid _ away
    change 2088 ≤ (p - (frameSP s - 1272#64)).toNat at d
    bv_omega
  have rsp : (extractCallee base u).regs.get .rsp = u.regs.get .rsp - 16#64 := by
    change (enterStack u).regs.get .rsp - 8#64 = _
    rw [enterStack_rsp _ e.live, BitVec.sub_sub]
    rfl
  have kept (r : GPR) (other : r ≠ .rsp) :
      (extractCallee base u).regs.get r = u.regs.get r :=
    (Regs.get_set_ne _ _ _ _ other.symm).trans ((enter_regs u e.live).2 r other)
  refine ⟨rfl, ?_, ?_, (kept _ (by decide)).trans e.saltPtr,
    (kept _ (by decide)).trans e.pointPtr, (kept _ (by decide)).trans e.scratchPtr,
    (kept _ (by decide)).trans e.prkPtr, e.data.keep preserved, outside,
    enterStack_live _ e.live, (enterStack_df _ e.live).trans e.direction⟩
  · rw [rsp, e.stack, BitVec.sub_sub]; rfl
  · unfold returnPC
    rw [calleeMem _ _ e.live, rsp]
    exact read64_write64 _ _ _

end Discv5.DeriveKeys.X86_64
