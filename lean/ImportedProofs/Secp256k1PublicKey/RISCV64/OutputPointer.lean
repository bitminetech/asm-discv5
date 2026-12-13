import ImportedProofs.Secp256k1PublicKey.RISCV64.RawPreparation
import ImportedProofs.Secp256k1PublicKey.RISCV64.ActuallyLinked

set_option maxRecDepth 16000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.AES128CTR.RISCV64 (runDecoded aesCall aes_call_effect)

set_option linter.unusedSimpArgs false in
private theorem orderAddress_output (s : CPU) : (execute readOrderAddress s).reg 18 = s.reg 18 := by
  simp (config := {decide := true}) [readOrderAddress, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem comparison_output (s : CPU) (ops : List BaseOp)
    (h : ∀ o ∈ ops, ∀ t : CPU, (o.step t).reg 18 = t.reg 18) :
    (Crypto.Poly1305.RISCV64.execute ops s).reg 18 = s.reg 18 := by
  induction ops generalizing s with
  | nil => rfl
  | cons o tail ih =>
    change (Crypto.Poly1305.RISCV64.execute tail (o.step s)).reg 18 = _
    exact (ih _ (fun op hit => h op (List.mem_cons_of_mem _ hit))).trans (h _ List.mem_cons_self s)

set_option maxHeartbeats 7000000 in
set_option linter.unusedSimpArgs false in
theorem dispatched_output (s : CPU) : (dispatched s).reg 18 = s.reg 11 := by
  change (Crypto.Poly1305.RISCV64.execute (compareCode ++ gateCode) (atCompare s)).reg 18 = _
  have keeps : ∀ op ∈ compareCode ++ gateCode, ∀ t : CPU, (op.step t).reg 18 = t.reg 18 := by
    intro op hit t
    let lift (x : BaseOp) : Crypto.X25519.Invert.RISCV64.Op := .core (.core x)
    have target : ((compareCode ++ gateCode).all (fun x => (lift x).registerTarget != some (18#5))) = true := by
      decide +kernel
    exact (lift op).keeps_register t 18 (by simpa using List.all_eq_true.mp target op hit)
  exact (comparison_output (atCompare s) (compareCode ++ gateCode) keeps).trans
    ((orderAddress_output _).trans ((coordinate_keeps 0 (execute openFrame s) 18
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (open_effect s).output))

set_option linter.unusedSimpArgs false in
private theorem call_arguments_preserve (s : CPU) :
    (execute mulArguments s).reg 18 = s.reg 18 ∧ (affineSite s).reg 18 = s.reg 18 := by
  constructor <;>
    simp (config := {decide := true}) [affineSite, affineArguments, mulArguments, execute,
      scalar, Crypto.P256.ModPow.RISCV64.move, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.put, CPU.reg]

private theorem call_keeps (s : CPU) (off : Crypto.RISCV64.Addr) : ((aesCall off).step s).reg 18 = s.reg 18 := by
  rw [aes_call_effect]
  simp (config := {decide := true}) [CPU.put,CPU.reg]

theorem mul_entry_output {s : CPU} (v : Prepared (dispatched s) (prepareSite s)) : (mulJump.step (multiplySite s)).reg 18 = s.reg 11 :=
  (call_keeps (multiplySite s) _).trans ((call_arguments_preserve (prepareSite s)).1.trans
    (v.output.trans (dispatched_output s)))

theorem affine_entry_output (s : CPU) : (enterAffine s).reg 18 = s.reg 18 :=
  (call_keeps (affineSite s) _).trans (call_arguments_preserve s).2

theorem child_outputs {s t u : CPU} (mul : ActualMulReturned s t) (affine : AffineResult (enterAffine t) u) :
    u.reg 18 = s.reg 18 := by
  have first : t.reg 18 = s.reg 18 := mul.saved (frameSlot 3) (by decide +kernel)
  have second : u.reg 18 = (enterAffine t).reg 18 := affine.saved ⟨3, by decide⟩
  exact second.trans ((affine_entry_output t).trans first)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
