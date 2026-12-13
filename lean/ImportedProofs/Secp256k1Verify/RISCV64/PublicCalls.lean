import ImportedProofs.Secp256k1Verify.RISCV64.WrapperPublic
import ImportedProofs.Secp256k1LiftX.RISCV64.PublicCalls

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (observations projectAll)
open Secp256k1LiftX.RISCV64 (fragment_trace)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (public_field)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem Site.trace_public (site : Site) {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) (order : s.reg 25 = t.reg 25) :
    observations site.path s = observations site.path t := by
  have flow : PublicFlow [0,2,25] s t := by
    refine ⟨pc,?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact sp
    · exact order
  exact terminal_trace flow (by cases site <;> decide +kernel) (fun _ => by cases site <;> rfl)

theorem Site.mul_trace_public (site : Site) (mul : site.child = .mul)
    {base : Addr} {s t : CPU}
    (locS : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (locT : t.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (sp : s.reg 2 = t.reg 2) (order : s.reg 25 = t.reg 25) :
    site.mulTrace s = site.mulTrace t := by
  have a := site.operands base s locS
  have b := site.operands base t locT
  have flow : PublicFlow [1,2,10,11,12,13] (site.calledState s) (site.calledState t) := by
    refine ⟨a.pc.trans b.pc.symm,?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a.link.trans b.link.symm
    · exact a.stack.trans (sp.trans b.stack.symm)
    · unfold Site.calledState Site.path
      rw [a.destination,b.destination,sp]
    · unfold Site.calledState Site.path
      rw [a.first,b.first,sp]
    · unfold Site.calledState Site.path
      rw [a.second,b.second,mul,sp]
    · unfold Site.calledState Site.path
      rw [a.modulus,b.modulus,mul,order]
  exact congrArg₂ List.append (site.trace_public (locS.trans locT.symm) sp order) (public_field .mul flow)

end Discv5.Imported.Secp256k1Verify.RISCV64
