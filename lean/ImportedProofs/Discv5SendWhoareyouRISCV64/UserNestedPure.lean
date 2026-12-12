import ImportedProofs.Discv5SendWhoareyouRISCV64.UserAESOperands

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64

set_option maxRecDepth 65536

theorem userGprExpanded {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (width : Nat) (ast expanded : instruction) (d : Reg) (value : Addr)
    (redirect : (executeSupported ast).run (setNextPC m (s.advance width).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.advance width).pc))
    (executes : (executeSupported expanded).run (setNextPC m (s.advance width).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance width).pc) d value)) :
    VirtualRetires layout m width ast ((s.advance width).put d value) := by
  have reduced : VirtualRetires layout m width expanded ((s.advance width).put d value) :=
    userRegisters view rfl (retireGprEffects m s view.regs width expanded d value executes)
  unfold VirtualRetires at reduced ⊢
  rw [retireScalar_of_expansion m s view.regs width ast expanded redirect (noRedirect_of_success executes)]
  exact reduced

theorem userSub {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d x y : Reg) :
    VirtualRetires layout m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB))
      ((Crypto.HMACSHA256.RISCV64.Op.sub d x y).step s) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4
    (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SUB)) d _ (run_RTYPE _ s (view.regs.next _) d x y .SUB))

theorem userCompressedSub {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d r : cregidx) :
    let dst := index (creg2reg_idx d)
    let rhs := index (creg2reg_idx r)
    VirtualRetires layout m 2 (.C_SUB (d, r)) ((Crypto.HMACSHA256.RISCV64.Op.sub dst dst rhs true).step s) := by
  intro dst rhs
  cases hdst : creg2reg_idx d with
  | Regidx rd =>
    cases hrhs : creg2reg_idx r with
    | Regidx rr =>
      have names : dst = rd ∧ rhs = rr := by simp only [dst, rhs, hdst, hrhs, index, and_self]
      rw [names.1, names.2]
      apply userGprExpanded view 2 (.C_SUB (d, r))
        (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB)) rd _
      · rw [executes_expanded (show expanded (.C_SUB (d, r)) = some
          (.ExecuteAs (.RTYPE (.Regidx rr, .Regidx rd, .Regidx rd, .SUB))) by
          simp only [expanded, execute_C_SUB, hdst, hrhs])]
        rfl
      · exact run_RTYPE _ s (view.regs.next _) rd rd rr .SUB

theorem userLui {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d : Reg) (imm : BitVec 20) :
    VirtualRetires layout m 4 (.UTYPE (imm, .Regidx d, .LUI))
      ((Crypto.HMACSHA256.RISCV64.Op.lui d ((imm ++ 0#12).signExtend 64)).step s) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4 (.UTYPE (imm, .Regidx d, .LUI)) d _
    (run_UTYPE _ s (view.regs.next _) d imm .LUI))

theorem userCompressedLui {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d : Reg) (imm : BitVec 6) (width : Nat) :
    let value := (((imm.signExtend 20) ++ 0#12).signExtend 64)
    VirtualRetires layout m width (.C_LUI (imm, .Regidx d))
      ((Crypto.HMACSHA256.RISCV64.Op.scalar ⟨.addi d 0 value, width⟩).step s) := by
  intro value
  have lowered : (Crypto.HMACSHA256.RISCV64.Op.scalar ⟨.addi d 0 value, width⟩).step s =
      (s.advance width).put d value := by
    simp [Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, show s.reg 0#5 = 0 from reg_zero s]
  rw [lowered]
  exact userGprExpanded view width (.C_LUI (imm, .Regidx d))
    (.UTYPE (imm.signExtend 20, .Regidx d, .LUI)) d value rfl
    (run_UTYPE _ s (view.regs.next _) d (imm.signExtend 20) .LUI)

theorem userJal {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (profile : UserDecodeProfile (setNextPC m (s.advance 4).pc))
    (d : Reg) (imm : BitVec 21) (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    VirtualRetires layout m 4 (.JAL (imm, .Regidx d))
      ((Crypto.HMACSHA256.RISCV64.Op.jal d (imm.signExtend 64)).step s) := by
  let link := (s.advance 4).pc
  let target := s.pc + imm.signExtend 64
  let next := setNextPC m link
  let redirect := setNextPC next target
  let written := writeGpr redirect d link
  let out := setPC written target
  have regs := view.regs.next link
  have executed := run_JAL next s regs d imm link _
    (lookup_setNextPC m link) aligned profile.misa (by decide)
  have nextPC : written.regs.get? .nextPC = some target := by simp [written, redirect]
  have memory : out.mem = m.mem := by
    change (writeGpr redirect d link).mem = m.mem
    rw [writeGpr_mem]
    rfl
  have retired := run_retireScalar m written s view.regs 4 (.JAL (imm, .Regidx d)) target executed nextPC
  refine userRegisters view rfl ⟨out, retired, ((regs.next target).put d link).setPC target, memory, ?_, ?_⟩
  · exact (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      (SystemRegistersAgree.writeGpr redirect d link)).trans (SystemRegistersAgree.setPC written target)
  · exact (((NativeEffects.next m link).trans (NativeEffects.next next target)).trans
      (NativeEffects.gpr redirect d link)).trans (NativeEffects.pc written target)

theorem userAddiw {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {width : Nat} {imm : BitVec 12} {x d : regidx}
    (decoded : (match expanded ast with | some (.ExecuteAs i) => i | _ => ast) = .ADDIW (imm, x, d)) :
    VirtualRetires layout m width ast
      ((s.advance width).put (index d) (((s.reg (index x)).setWidth 32 + imm.signExtend 32).signExtend 64)) := by
  cases x with | Regidx x =>
    cases d with | Regidx d =>
      split at decoded
      next inner expansion =>
        rw [decoded] at expansion
        apply userGprExpanded view width ast (.ADDIW (imm, .Regidx x, .Regidx d)) d _
        · rw [executes_expanded expansion]; rfl
        · exact run_ADDIW _ s (view.regs.next _) d x imm
      next =>
        rw [decoded]
        exact userRegisters view rfl (retireGprEffects m s view.regs width
          (.ADDIW (imm, .Regidx x, .Regidx d)) d _ (run_ADDIW _ s (view.regs.next _) d x imm))

theorem userMul {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (high : Bool) (d x y : Reg) :
    VirtualRetires layout m 4 (mulInstruction high d x y) ((Crypto.Poly1305.RISCV64.Op.mul high d x y).step s) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4 (mulInstruction high d x y) d _
    (run_MUL _ s (view.regs.next _) d x y high))

theorem userSltu {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d x y : Reg) :
    VirtualRetires layout m 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SLTU))
      ((Crypto.Poly1305.RISCV64.Op.sltu d x y).step s) :=
  userRegisters view rfl (retireGprEffects m s view.regs 4 (.RTYPE (.Regidx y, .Regidx x, .Regidx d, .SLTU)) d _
    (run_RTYPE _ s (view.regs.next _) d x y .SLTU))

end Discv5.SendWhoareyou.RISCV64
