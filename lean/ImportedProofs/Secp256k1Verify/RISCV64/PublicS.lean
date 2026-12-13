import ImportedProofs.Secp256k1Verify.RISCV64.PublicRange

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX.RISCV64 (fragment_trace)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem store_scalar_public (off : Crypto.RISCV64.Addr) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (storeScalar off) s = observations (storeScalar off) t := by
  have flow : PublicFlow [2] s t := ⟨pc, fun r h => by
    have eq : r = 2 := by simpa using h
    rw [eq,sp]⟩
  exact fragment_trace flow (by rfl)

private theorem read_s_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (sig : s.reg 19 = t.reg 19) : sPrefixTrace s = sPrefixTrace t := by
  have a : StoredScalar 0x220#64 s (storedR s) := store_scalar_effect s _
  have b : StoredScalar 0x220#64 t (storedR t) := store_scalar_effect t _
  have advance : (storedR s).pc = (storedR t).pc := by rw [a.pc,b.pc,pc]
  have pointer : (storedR s).reg 19 = (storedR t).reg 19 := by
    change (CPU.mk 0 (storedR s).regs s.mem).reg 19 = (CPU.mk 0 (storedR t).regs t.mem).reg 19
    rw [a.registers,b.registers]
    exact sig
  have flow : PublicFlow [0,19] (storedR s) (storedR t) := by
    refine ⟨advance,?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact pointer
  unfold sPrefixTrace
  rw [store_scalar_public 0x220#64 pc sp, fragment_trace flow (by decide +kernel)]

private theorem half_pointer_public {s t : CPU} (pc : s.pc = t.pc) :
    observations halfOrderAddress s = observations halfOrderAddress t :=
  fragment_trace (known := []) ⟨pc, fun _ h => (List.not_mem_nil h).elim⟩ (by decide +kernel)

private theorem half_compare_public {s t : CPU} (pc : s.pc = t.pc) (ptr : s.reg 30 = t.reg 30) :
    observations sBoundGate s = observations sBoundGate t := by
  have flow : PublicFlow [0,30] s t := by
    refine ⟨pc,?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact ptr
  exact terminal_trace flow (by decide +kernel) (fun _ => rfl)

theorem SamePublic.s_gate {s t l m u v : CPU} (same : SamePublic s t)
    (a : RTest s l u) (b : RTest t m v) {x y : List (List Access)}
    (first : SObserved s u x) (second : SObserved t v y) : x = y := by
  have pc : u.pc = v.pc := by rw [a.pc,b.pc,same.pc,same.signatureR]
  have sp : u.reg 2 = v.reg 2 := by rw [a.stack,b.stack,same.stack]
  have sig : u.reg 19 = v.reg 19 := by rw [a.signature,b.signature,same.signature]
  have main (left : (loadedS u).pc = s.pc + 0x30e#64) (right : (loadedS v).pc = t.pc + 0x30e#64) :
      sLead u = sLead v := by
    have endPC := left.trans ((congrArg (· + 0x30e#64) same.pc).trans right.symm)
    exact congrArg₂ List.append (read_s_public pc sp sig) (zero_gate_public 0x3f4#64 endPC)
  cases first with
  | zero zl pl =>
    cases second with
    | zero zr pr => exact main pl pr
    | nonzero nr => exact False.elim (nr (same.signatureS.symm.trans zl))
  | nonzero nl pl lnext lpc lptr =>
    cases second with
    | zero zr => exact False.elim (nl (same.signatureS.trans zr))
    | nonzero nr pr rnext rpc rptr =>
      rw [main pl pr, half_pointer_public (lnext.trans ((congrArg (· + 0x31e#64) same.pc).trans rnext.symm)),
        half_compare_public (lpc.trans ((congrArg (· + 0x326#64) same.pc).trans rpc.symm))
          (lptr.trans ((congrArg (· + 0x1968#64) same.pc).trans rptr.symm))]

end Discv5.Imported.Secp256k1Verify.RISCV64
