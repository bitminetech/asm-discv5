import ImportedProofs.Secp256k1Verify.ARM64.Public
import ImportedProofs.Secp256k1Verify.ARM64.PointProducts
import ImportedProofs.Secp256k1PointMul.ARM64.Equal

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters operations checkedFlow paired_flow)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem Site.public_entry (site : Site) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (stack : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running) :
    (decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)]) =
      (decodedEvents site.arguments t ++ [instructionObservation site.branch (runDecoded site.arguments t)]) := by
  let flow := fixedRegisters [] site.arguments
  have valid : checkedFlow [] flow = true := by cases site <;> decide +kernel
  have flags : needsFlags (operations flow) = false := by cases site <;> decide +kernel
  have start : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, stack, fun _ held => (List.not_mem_nil held).elim⟩
  have code : operations flow = site.arguments := by
    cases site <;> rfl
  have status (start : State) : (runDecoded site.arguments start).status = (site.enter start).status := by
    cases site <;> rfl
  have ls : (runDecoded (operations flow) s).status = .Running := by
    rw [code, status]
    exact (site.operands base s pcS).status.trans liveS
  have lt : (runDecoded (operations flow) t).status = .Running := by
    rw [code, status]
    exact (site.operands base t pcT).status.trans liveT
  obtain ⟨front, regs⟩ := paired_flow flow start (fun h => by rw [flags] at h; contradiction) valid ls lt
  rw [code] at front regs
  exact congrArg₂ List.append front (congrArg List.singleton
    (call_observation_public (BitVec.ofNat 64 (site.child.entryOffset - site.offset)) regs.pc regs.stack))

theorem Product.public_trace (product : Product) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 product.site.argumentOffset)
    (pcT : t.pc = base + BitVec.ofNat 64 product.site.argumentOffset)
    (stack : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation} (left : ProductTrace base product s a)
    (right : ProductTrace base product t b) : a = b := by
  obtain ⟨invA, ta, sa, ga, ea, rfl⟩ := left
  obtain ⟨invB, tb, sb, gb, eb, rfl⟩ := right
  have ra := product.site.operands base s pcS
  have rb := product.site.operands base t pcT
  have same : Secp256k1PointMul.ARM64.SamePublic invA invB := by
    constructor
    · rw [ga, gb]
      exact ra.stack.trans (stack.trans rb.stack.symm)
    · rw [ga, gb]
      exact ra.destination.trans ((congrArg (· + BitVec.ofNat 64 product.site.destination) stack).trans rb.destination.symm)
    · rw [ga, gb]
      exact ra.first.trans ((congrArg (· + BitVec.ofNat 64 product.site.operand) stack).trans rb.first.symm)
    · rw [ga, gb]
      cases product
      all_goals exact ra.second.trans ((congrArg (· + _) stack).trans rb.second.symm)
    · rw [ga, gb]
      exact ra.lr.trans rb.lr.symm
  exact congrArg₂ List.append (product.site.public_entry pcS pcT stack liveS liveT)
    (ea.public_trace same eb)

theorem ProductsTrace.public_trace {base : Word} {s t : State}
    (pcS : s.pc = base + 0x258#64) (pcT : t.pc = base + 0x258#64)
    (stack : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation} (left : ProductsTrace base s a)
    (right : ProductsTrace base t b) : a = b := by
  obtain ⟨u, _, _, ga, qa, pa, sa, la, rfl⟩ := left
  obtain ⟨v, _, _, gb, qb, pb, sb, lb, rfl⟩ := right
  exact congrArg₂ List.append
    (Product.generator.public_trace pcS pcT stack liveS liveT ga gb)
    (Product.publicKey.public_trace pa pb (sa.trans (stack.trans sb.symm)) la lb qa qb)

end Discv5.Imported.Secp256k1Verify.ARM64
