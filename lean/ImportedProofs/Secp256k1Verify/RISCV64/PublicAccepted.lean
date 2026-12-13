import ImportedProofs.Secp256k1Verify.RISCV64.PublicRejection
import ImportedProofs.Secp256k1Verify.RISCV64.PublicZeroR
import ImportedProofs.Secp256k1Verify.RISCV64.PublicLocal
import ImportedProofs.Secp256k1Verify.RISCV64.PublicScalars
import ImportedProofs.Secp256k1Verify.RISCV64.PublicPoints

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Access reg_zero)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.X25519.Invert.RISCV64 (observations)
open Secp256k1LiftX (liftX ProjectivePoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem stage_flow {u v : CPU} (pc : u.pc = v.pc)
    (sp : u.reg 2 = v.reg 2) (table : u.reg 25 = v.reg 25) : PublicFlow [0,2,25] u v := by
  refine ⟨pc,?_⟩
  intro r hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · rw [reg_zero,reg_zero]
  · exact sp
  · exact table

private theorem accepted_trace_public {s t u v : CPU} (same : SamePublic s t)
    (h : CallableEntry s) (k : CallableEntry t) {x y : List (List Access)}
    (a : AcceptedTrace s u x) (b : AcceptedTrace t v y) : x = y := by
  obtain ⟨_,_,startA,preparedA,_,_,endA,_,_,_,_,rA,testA,sA,gateA,hashA,pointA,pointPcA,scalarsA,pointsA,pcA,spA,outA,rfl⟩ := a
  obtain ⟨_,_,startB,preparedB,_,_,endB,_,_,_,_,rB,testB,sB,gateB,hashB,pointB,pointPcB,scalarsB,pointsB,pcB,spB,outB,rfl⟩ := b
  have readHash : PublicFlow [0,2,18,25] startA startB := by
    refine ⟨by rw [gateA.pc,gateB.pc,same.pc,same.signatureS],?_⟩
    intro n hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · rw [gateA.stack,gateB.stack,same.stack]
    · rw [gateA.hash,gateB.hash,same.hash]
    · rw [gateA.modulus,gateB.modulus,same.pc]
  have prepare : PublicFlow [0,2,25] preparedA preparedB := stage_flow (by rw [hashA.pc,hashB.pc,same.pc])
    (by rw [hashA.state.stack,hashB.state.stack,same.stack])
    (by rw [hashA.state.orderPtr,hashB.state.orderPtr,same.pc])
  have verdict : PublicFlow [0,2,25] endA endB := stage_flow (by rw [pointPcA,pointPcB,same.pc])
    (by rw [pointA.stack,pointB.stack,same.stack])
    (by rw [pointA.orderPtr,pointB.orderPtr,same.pc])
  rw [same.r_gate h k rA rB, same.s_gate testA testB sA sB, hash_trace_public readHash,
    prepare_trace_public prepare, scalarsA.public same.pc same.stack scalarsB,
    pointsA.public same.pc same.stack pointsB, decision_trace_public verdict,
    publish_public (pcA.trans ((congrArg (· + 0x70e#64) same.pc).trans pcB.symm))
      (spA.trans ((congrArg (· - 944#64) same.stack).trans spB.symm))
      (outA.trans (same.output.trans outB.symm))]

theorem SamePublic.serial {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (left : CurveConstants s) (right : CurveConstants t) :
    ∃ events a b, Replay (images s.pc) s events a ∧ Replay (images t.pc) t events b ∧
      a.pc = s.reg 1 ∧ b.pc = t.reg 1 := by
  cases key : liftX (inputTag s) (inputX s) with
  | none => exact same.invalid_key h k key
  | some p =>
    have keyB : liftX (inputTag t) (inputX t) = some p := by rw [← same.tag,← same.coordinate,key]
    have valid : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
    by_cases zero : rValue s = 0
    · exact same.zero_r h k valid zero
    by_cases range : rValue s < order
    · by_cases bad : sValue s = 0 ∨ halfOrder < sValue s
      · exact same.bad_s h k left right valid zero range bad
      have rPos : 0 < rValue s := by omega
      have sPos : 0 < sValue s := by omega
      have sBound : sValue s ≤ halfOrder := by omega
      obtain ⟨_,a,ex,runA,doneA,_,_,_,traceA⟩ :=
        h.accepted_observed left key rPos range sPos sBound
      obtain ⟨_,b,ey,runB,doneB,_,_,_,traceB⟩ :=
        k.accepted_observed right keyB (same.signatureR ▸ rPos) (same.signatureR ▸ range)
          (same.signatureS ▸ sPos) (same.signatureS ▸ sBound)
      rw [← accepted_trace_public same h k traceA traceB] at runB
      exact ⟨ex,a,b,runA,runB,doneA.pc,doneB.pc⟩
    · exact same.large_r h k left right valid (by omega)

end Discv5.Imported.Secp256k1Verify.RISCV64
