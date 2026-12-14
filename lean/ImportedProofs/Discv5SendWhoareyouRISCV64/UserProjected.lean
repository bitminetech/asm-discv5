import ImportedProofs.Discv5SendWhoareyouRISCV64.UserNestedPure

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem scalar_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalar inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalar at decoded
  split at decoded <;> try cases decoded
  · simp [validOperands]
    bv_kernel
  · rename_i branch
    cases branch <;> cases decoded

private theorem scalarOp_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalarOp inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalarOp at decoded
  split at decoded
  · cases decoded
    decide
  · split at decoded <;> exact scalar_addi_valid decoded

private theorem hmacProjected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Crypto.HMACSHA256.RISCV64.Op}
    (even : s.pc.toNat % 2 = 0) (valid : validHmac op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : hmacInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data projection ⊢
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases y; cases x; cases d; subst bytes
    exact userSub view _ _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact userLui view _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact userJal view profile _ _ (evenAddress_add even (beq_iff_eq.mp valid))
  next d r =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact userCompressedSub view d r
  next operands =>
    obtain ⟨imm, d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64), bytes⟩) =
      some op at projection
    obtain rfl := Option.some.inj projection
    exact userCompressedLui view _ imm bytes
  next =>
    cases form : scalarOp ast with
    | none => simp [shaInstruction, form] at projection
    | some o =>
      have same : Crypto.HMACSHA256.RISCV64.Op.scalar ⟨o, bytes⟩ = op := by
        simpa [shaInstruction, form] using projection
      subst op
      have admissible : validOperands o = true := by
        cases o with
        | addi => exact scalarOp_addi_valid form
        | _ => exact valid
      exact projectedVirtual view form admissible even profile data
        (fun a h => permissions a (List.mem_cons_of_mem _ h))

private theorem chachaProjected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Crypto.ChaCha20.RISCV64.Op}
    (even : s.pc.toNat % 2 = 0) (valid : validChaCha op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : chachaInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data projection ⊢
  unfold chachaInstruction at projection
  simp only at projection
  split at projection
  next raw x d normal =>
    obtain rfl := Option.some.inj projection
    exact userAddiw view normal
  next =>
    cases decoded : hmacInstruction (bytes, ast) with
    | none => simp [decoded] at projection
    | some inner =>
      have same : Crypto.ChaCha20.RISCV64.Op.core inner = op := by simpa [decoded] using projection
      subst op
      subst bytes
      exact hmacProjected view even valid profile data permissions decoded

private theorem polyProjected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (even : s.pc.toNat % 2 = 0) (valid : validPoly op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : polyInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data projection ⊢
  unfold polyInstruction at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases x; cases y; cases d; subst bytes
    exact userMul view false _ _ _
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases x; cases y; cases d; subst bytes
    exact userMul view true _ _ _
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases x; cases y; cases d; subst bytes
    exact userSltu view _ _ _
  next =>
    cases decoded : chachaInstruction (bytes, ast) with
    | none => simp [decoded] at projection
    | some inner =>
      have same : Crypto.Poly1305.RISCV64.Op.core inner = op := by simpa [decoded] using projection
      subst op
      subst bytes
      exact chachaProjected view even valid profile data permissions decoded

theorem aesProjected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (even : s.pc.toNat % 2 = 0) (valid : validAES op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : aesInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data projection ⊢
  unfold aesInstruction at projection
  simp only at projection
  split at projection
  next imm b d =>
    obtain rfl := Option.some.inj projection
    cases b with | Regidx b =>
      cases d with | Regidx d =>
        subst bytes
        have within : Access.read (s.reg b + imm.signExtend 64) .word ∈
            (Crypto.AES128CTR.RISCV64.Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Crypto.AES128CTR.RISCV64.Op.accesses]
        exact userLWU view data b d imm (permissions _ within)
  next b d =>
    obtain rfl := Option.some.inj projection
    cases b; cases d; subst bytes
    exact userSEQZ view _ _
  next imm b d =>
    obtain rfl := Option.some.inj projection
    cases b; cases d; subst bytes
    exact userXORI view _ _ _
  next imm b =>
    obtain rfl := Option.some.inj projection
    cases b; subst bytes
    exact userBGEZ view profile _ _ (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    cases decoded : polyInstruction (bytes, ast) with
    | none => simp [decoded] at projection
    | some inner =>
      have same : Crypto.AES128CTR.RISCV64.Op.core inner = op := by simpa [decoded] using projection
      subst op
      subst bytes
      exact polyProjected view even valid profile data permissions decoded

/-- The instruction width and AST come from the Sail fetch result. -/
def Fetched (m : RegisterMachine) (width : Nat) (ast : LeanRV64D.instruction) : Prop :=
  ∃ bits, (LeanRV64D.Functions.fetch ()).run m = .ok bits m ∧
    Crypto.RISCV64.SailPort.decodeFetched m bits = some (width, .ok ast m)

end Discv5.SendWhoareyou.RISCV64
