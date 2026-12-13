import ImportedProofs.Secp256k1Verify.RISCV64.PublicZeroR
import ImportedProofs.Secp256k1Verify.RISCV64.PublicS

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Secp256k1LiftX (liftX)
open Crypto.HMACSHA256 (regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem SamePublic.invalid_key {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (invalid : liftX (inputTag s) (inputX s) = none) :
    ∃ events a b, Replay (images s.pc) s events a ∧ Replay (images t.pc) t events b ∧
      a.pc = s.reg 1 ∧ b.pc = t.reg 1 := by
  have other : liftX (inputTag t) (inputX t) = none := by rw [← same.tag,← same.coordinate]; exact invalid
  obtain ⟨a, x, p, resultA, _, first⟩ := h.geometry.rejected_call h.constants h.lift_fetch invalid
  obtain ⟨b, y, q, resultB, _, second⟩ := k.geometry.rejected_call k.constants k.lift_fetch other
  rw [← same.reject_trace h k first second] at q
  exact ⟨x,a,b,p,q,resultA.pc,resultB.pc⟩

theorem SamePublic.large_r {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (curve : CurveConstants s) (other : CurveConstants t)
    (key : liftX (inputTag s) (inputX s) ≠ none) (large : order ≤ rValue s) :
    ∃ events a b, Replay (images s.pc) s events a ∧ Replay (images t.pc) t events b ∧
      a.pc = s.reg 1 ∧ b.pc = t.reg 1 := by
  have keyB : liftX (inputTag t) (inputX t) ≠ none := by rw [← same.tag,← same.coordinate]; exact key
  have nonzero : rValue s ≠ 0 := by have positive := order_positive; omega
  obtain ⟨l,u,x,retA,p,a,obsA,_⟩ := h.r_gate_trace curve key nonzero
  obtain ⟨m,v,y,retB,q,b,obsB,_⟩ := k.r_gate_trace other keyB (by rw [← same.signatureR]; exact nonzero)
  have largeT : order ≤ rValue t := same.signatureR ▸ large
  have pcA : u.pc = s.pc + 0x70e#64 := by rw [a.pc,if_neg (by omega)]
  have pcB : v.pc = t.pc + 0x70e#64 := by rw [b.pc,if_neg (by omega)]
  obtain ⟨tailA,finishA⟩ := h.geometry.publish_and_leave p pcA a.stack a.output
    (fun i => by rw [a.memory]; exact h.geometry.lift_return_saved retA i)
  obtain ⟨tailB,finishB⟩ := k.geometry.publish_and_leave q pcB b.stack b.output
    (fun i => by rw [b.memory]; exact k.geometry.lift_return_saved retB i)
  have leaves := publish_public (pcA.trans ((congrArg (· + 0x70e#64) same.pc).trans pcB.symm))
    (a.stack.trans ((congrArg (· - 944#64) same.stack).trans b.stack.symm))
    (a.output.trans (same.output.trans b.output.symm))
  have full := q.append tailB
  rw [← same.r_gate h k obsA obsB,← leaves] at full
  exact ⟨_,_,_,p.append tailA,full,finishA.pc,finishB.pc⟩

theorem SamePublic.bad_s {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (curve : CurveConstants s) (other : CurveConstants t) (key : liftX (inputTag s) (inputX s) ≠ none)
    (nonzero : rValue s ≠ 0) (small : rValue s < order) (bad : sValue s = 0 ∨ halfOrder < sValue s) :
    ∃ events a b, Replay (images s.pc) s events a ∧ Replay (images t.pc) t events b ∧
      a.pc = s.reg 1 ∧ b.pc = t.reg 1 := by
  have keyB : liftX (inputTag t) (inputX t) ≠ none := by rw [← same.tag,← same.coordinate]; exact key
  obtain ⟨l,u,x,retA,p,a,obsA,_⟩ := h.r_gate_trace curve key nonzero
  obtain ⟨m,v,y,retB,q,b,obsB,_⟩ := k.r_gate_trace other keyB (by rw [← same.signatureR]; exact nonzero)
  obtain ⟨j,ex,midA,gateA,_,sa⟩ := h.geometry.s_gate_observed curve p retA a small
  obtain ⟨z,ey,midB,gateB,_,sb⟩ := k.geometry.s_gate_observed other q retB b (same.signatureR ▸ small)
  have pcA : j.pc = s.pc + 0x70e#64 := by rw [gateA.pc,if_pos bad]
  have pcB : z.pc = t.pc + 0x70e#64 := by rw [gateB.pc,if_pos (same.signatureS ▸ bad)]
  have kept {initial before after : CPU} (entry : Entry initial)
      (ret : LiftReturned initial before) (stage : STest initial before after) :=
    entry.frame_saved (fun p hit => stage.changes p (fun update =>
      regionSlices_disjoint _ 1536 32 1824 104 entry.stackRead.extent (by decide)
        (by change 1824 + 104 ≤ 1936; decide) p ⟨update,hit⟩)) (entry.lift_return_saved ret)
  have savedA := kept h.geometry retA gateA
  have savedB := kept k.geometry retB gateB
  obtain ⟨tailA,finishA⟩ := h.geometry.publish_and_leave (p.append midA) pcA gateA.stack gateA.output savedA
  obtain ⟨tailB,finishB⟩ := k.geometry.publish_and_leave (q.append midB) pcB gateB.stack gateB.output savedB
  have leaves := publish_public (pcA.trans ((congrArg (· + 0x70e#64) same.pc).trans pcB.symm))
    (gateA.stack.trans ((congrArg (· - 944#64) same.stack).trans gateB.stack.symm))
    (gateA.output.trans (same.output.trans gateB.output.symm))
  have full := (q.append midB).append tailB
  rw [← same.r_gate h k obsA obsB,← same.s_gate a b sa sb,← leaves] at full
  exact ⟨_,_,_,(p.append midA).append tailA,full,finishA.pc,finishB.pc⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
