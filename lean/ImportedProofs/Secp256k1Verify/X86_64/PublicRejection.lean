import ImportedProofs.Secp256k1Verify.X86_64.PublicZeroR
import ImportedProofs.Secp256k1Verify.X86_64.PublicS

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem SamePublic.invalid_key {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (invalid : liftX (inputTag s) (inputX s) = none) :
    ∃ events u v, LinkedReplay (family s.rip) a s events u ∧ LinkedReplay (family t.rip) b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  have other : liftX (inputTag t) (inputX t) = none := by rw [← same.tag,← same.coordinate]; exact invalid
  obtain ⟨u,x,p,resultA,_,first⟩ := h.reject hs invalid
  obtain ⟨v,y,q,resultB,_,second⟩ := k.reject ht other
  rw [← same.reject_trace h k hs ht first second] at q
  exact ⟨x,u,v,p,q,resultA.pc,resultB.pc⟩

theorem SamePublic.large_r {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (curve : CurveConstants s) (other : CurveConstants t)
    (key : liftX (inputTag s) (inputX s) ≠ none) (large : order ≤ rValue s) :
    ∃ events u v, LinkedReplay (family s.rip) a s events u ∧ LinkedReplay (family t.rip) b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  have keyB : liftX (inputTag t) (inputX t) ≠ none := by rw [← same.tag,← same.coordinate]; exact key
  have nonzero : rValue s ≠ 0 := by have positive := order_positive; omega
  obtain ⟨l,u,x,retA,p,testA,obsA,_⟩ := h.r_gate_trace curve hs key nonzero
  obtain ⟨m,v,y,retB,q,testB,obsB,_⟩ := k.r_gate_trace other ht keyB (by rw [← same.signatureR]; exact nonzero)
  have largeT : order ≤ rValue t := same.signatureR ▸ large
  have pcA : u.rip = s.rip + 0x453#64 := by rw [testA.pc,if_neg (by omega)]
  have pcB : v.rip = t.rip + 0x453#64 := by rw [testB.pc,if_neg (by omega)]
  obtain ⟨tailA,finishA⟩ := h.publish_and_leave pcA testA.live testA.stack testA.output
    (by rw [testA.memory]; exact h.lift_return_link retA)
    (fun i => by rw [testA.memory]; exact h.lift_return_saved retA i)
    (p.keeps_code (h.executable .verify) (h.code .verify))
  obtain ⟨tailB,finishB⟩ := k.publish_and_leave pcB testB.live testB.stack testB.output
    (by rw [testB.memory]; exact k.lift_return_link retB)
    (fun i => by rw [testB.memory]; exact k.lift_return_saved retB i)
    (q.keeps_code (k.executable .verify) (k.code .verify))
  have leaves := publish_public (pcA.trans ((congrArg (· + 0x453#64) same.pc).trans pcB.symm))
    (testA.stack.trans ((congrArg (· - 888#64) same.sp).trans testB.stack.symm))
    (testA.output.trans (same.output.trans testB.output.symm)) testA.live testB.live
  have full := q.append tailB
  rw [← same.r_gate h k hs ht obsA obsB,← leaves] at full
  exact ⟨_,_,_,p.append tailA,full,finishA.pc,finishB.pc⟩

private theorem Entry.finish_bad_s {s u t : Cpu} {a : Authority} {pre : List Crypto.X86_64.Event}
    (h : Entry s a) (path : LinkedReplay (family s.rip) a s pre u) (ret : LiftReturned s t)
    (gate : STest s t u) (bad : sValue s = 0 ∨ halfOrder < sValue s) :
    LinkedReplay (family s.rip) a u (publishTrace u) (finished u) ∧ Finished s u (finished u) := by
  have atPub : u.rip = s.rip + 0x453#64 := by rw [gate.pc,if_pos bad]
  have fits : 1464 + 32 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have inside := regionSlice_inside (stack s) 1464 32 h.stackRead.extent fits
  have apart := regionSlices_disjoint (stack s) 1464 32 1760 48 h.stackRead.extent
    (by decide) (by change 1760 + 48 ≤ 1808; decide)
  have link := h.frame_link (fun p hit => gate.changes p (fun update => h.stack_link p ⟨inside p update,hit⟩))
    (h.lift_return_link ret)
  have saved := h.frame_saved (fun p hit => gate.changes p (fun update => apart p ⟨update,hit⟩))
    (h.lift_return_saved ret)
  exact h.publish_and_leave atPub gate.live gate.stack gate.output link saved
    (path.keeps_code (h.executable .verify) (h.code .verify))

theorem SamePublic.bad_s {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (curve : CurveConstants s) (other : CurveConstants t) (key : liftX (inputTag s) (inputX s) ≠ none)
    (nonzero : rValue s ≠ 0) (small : rValue s < order) (bad : sValue s = 0 ∨ halfOrder < sValue s) :
    ∃ events u v, LinkedReplay (family s.rip) a s events u ∧ LinkedReplay (family t.rip) b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  have keyB : liftX (inputTag t) (inputX t) ≠ none := by rw [← same.tag,← same.coordinate]; exact key
  obtain ⟨l,u,x,retA,p,testA,obsA,_⟩ := h.r_gate_trace curve hs key nonzero
  obtain ⟨m,v,y,retB,q,testB,obsB,_⟩ := k.r_gate_trace other ht keyB (by rw [← same.signatureR]; exact nonzero)
  obtain ⟨j,ex,midA,gateA,_,sa⟩ := h.s_gate_observed curve p retA testA small
  obtain ⟨z,ey,midB,gateB,_,sb⟩ := k.s_gate_observed other q retB testB (same.signatureR ▸ small)
  obtain ⟨tailA,retLeft⟩ := h.finish_bad_s (p.append midA) retA gateA bad
  obtain ⟨tailB,retRight⟩ := k.finish_bad_s (q.append midB) retB gateB (same.signatureS ▸ bad)
  have pc : j.rip = z.rip := by rw [gateA.pc,gateB.pc,same.pc,same.signatureS]
  have leaves := publish_public pc
    (gateA.stack.trans ((congrArg (· - 888#64) same.sp).trans gateB.stack.symm))
    (gateA.output.trans (same.output.trans gateB.output.symm)) gateA.live gateB.live
  have full := (q.append midB).append tailB
  rw [← same.r_gate h k hs ht obsA obsB,← same.s_gate testA testB sa sb,← leaves] at full
  exact ⟨_,_,_,(p.append midA).append tailA,full,retLeft.pc,retRight.pc⟩

end Discv5.Imported.Secp256k1Verify.X86_64
