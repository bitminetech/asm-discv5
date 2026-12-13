import ImportedProofs.Secp256k1Verify.RISCV64.PublicCalls
import ImportedProofs.Secp256k1Verify.RISCV64.InverseLocal
import Proofs.P256ModPow.RISCVPublicCall

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Access reg_zero)
open Crypto.P256.ModPow.RISCV64 (Invocation initialExponent entryPublic)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (OctetAgreement)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem agree_reg {s t : CPU} (h : OctetAgreement s t) (r : Reg) : s.reg r = t.reg r :=
  congrArg (fun regs => (CPU.mk 0 regs t.mem).reg r) h.registers

private theorem inverse_called {s t u v : CPU} (same : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) {x y : List (List Access)}
    (a : InverseTrace s u x) (b : InverseTrace t v y) :
    PublicFlow [0,1,2,10,11,12,13] (inverseSite.calledState u) (inverseSite.calledState v) := by
  have bPC : v.pc = s.pc + BitVec.ofNat 64 inverseSite.argumentOffset := by rw [b.pc,same]
  have l := inverseSite.operands s.pc u a.pc
  have r := inverseSite.operands s.pc v bPC
  have sp : u.reg 2 = v.reg 2 := by rw [a.sp,b.sp,stack]
  have table : u.reg 25 = v.reg 25 := by rw [a.orderPtr,b.orderPtr,same]
  refine ⟨l.pc.trans r.pc.symm,?_⟩
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reg_zero,reg_zero]
  · exact l.link.trans r.link.symm
  · exact l.stack.trans (sp.trans r.stack.symm)
  · unfold Site.calledState Site.path
    rw [l.destination,r.destination,sp]
  · unfold Site.calledState Site.path
    rw [l.first,r.first,sp]
  · unfold Site.calledState Site.path
    rw [l.second,r.second]
    rfl
  · unfold Site.calledState Site.path
    rw [l.modulus,r.modulus,table]
    rfl

theorem InverseTrace.public {s t u v : CPU} (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2)
    {x y : List (List Access)} (a : InverseTrace s u x) (b : InverseTrace t v y) : x = y := by
  have flow := inverse_called pc stack a b
  have sameBase : powerBase t = powerBase s := by unfold powerBase; rw [pc]
  obtain ⟨left, hl, el, rfl⟩ := a.child
  have tail := b.child
  unfold PowerTrace at tail
  rw [sameBase] at tail
  obtain ⟨right, hr, er, rfl⟩ := tail
  have eqreg (r : Reg) (hit : r ∈ [0,1,2,10,11,12,13]) :
      left.cpu.reg r = right.cpu.reg r :=
    (agree_reg hl r).trans ((flow.regs r hit).trans (agree_reg hr r).symm)
  have child : left.trace = right.trace := left.public_trace
    ⟨⟨hl.pc.trans (flow.pc.trans hr.pc.symm),fun r hit => eqreg r (by
      simp only [entryPublic,List.mem_cons,List.not_mem_nil,or_false] at hit ⊢
      tauto)⟩,el.trans (a.exponent.trans (b.exponent.symm.trans er.symm)),eqreg 1 (by decide)⟩
  exact congrArg₂ List.append (inverseSite.trace_public (by rw [a.pc,b.pc,pc])
    (by rw [a.sp,b.sp,stack]) (by rw [a.orderPtr,b.orderPtr,pc])) child

end Discv5.Imported.Secp256k1Verify.RISCV64
