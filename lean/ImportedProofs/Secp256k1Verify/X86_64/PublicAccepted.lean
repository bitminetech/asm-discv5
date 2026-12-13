import ImportedProofs.Secp256k1Verify.X86_64.PublicRejection
import ImportedProofs.Secp256k1Verify.X86_64.PublicZeroR
import ImportedProofs.Secp256k1Verify.X86_64.PublicLocal
import ImportedProofs.Secp256k1Verify.X86_64.PublicScalars
import ImportedProofs.Secp256k1Verify.X86_64.PublicPoints

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem accepted_trace_public {s t u v : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (ha : ScopedAuthority (scope s) a) (hb : ScopedAuthority (scope t) b)
    {x y : List Event} (left : AcceptedTrace s u a x) (right : AcceptedTrace t v b y) : x = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rA,testA,sA,hA,pA,cA,tA,dA,aAt,aDst,rfl⟩ := left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rB,testB,sB,hB,pB,cB,tB,dB,bAt,bDst,rfl⟩ := right
  rw [same.r_gate h k ha hb rA rB, same.s_gate testA testB sA sB, hA.public same hB,
    pA.public same.pc same.sp pB, cA.public h same.pc same.sp cB, tA.public h same.pc same.sp tB,
    dA.public same.pc same.sp dB,
    publish_public (by rw [aAt.pc,bAt.pc,same.pc]) (by rw [aAt.sp,bAt.sp,same.sp])
      (aDst.trans (same.output.trans bDst.symm)) aAt.live bAt.live]

theorem SamePublic.serial {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (ha : ScopedAuthority (scope s) a) (hb : ScopedAuthority (scope t) b)
    (left : CurveConstants s) (right : CurveConstants t) (fieldA : FieldConstants s) (fieldB : FieldConstants t)
    (alignA : s.rip.toNat % 8 = 0) (alignB : t.rip.toNat % 8 = 0) :
    ∃ events u v, LinkedReplay (fullFamily s.rip) a s events u ∧ LinkedReplay (fullFamily t.rip) b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  cases key : liftX (inputTag s) (inputX s) with
  | none =>
    obtain ⟨events,u,v,p,q,rp,rq⟩ := same.invalid_key h k ha hb key
    exact ⟨events,u,v,widen_replay p,widen_replay q,rp,rq⟩
  | some p =>
    have keyB : liftX (inputTag t) (inputX t) = some p := by rw [← same.tag,← same.coordinate,key]
    have valid : liftX (inputTag s) (inputX s) ≠ none := by rw [key]; exact Option.some_ne_none _
    by_cases zero : rValue s = 0
    · obtain ⟨events,u,v,p,q,rp,rq⟩ := same.zero_r h k ha hb valid zero
      exact ⟨events,u,v,widen_replay p,widen_replay q,rp,rq⟩
    by_cases range : rValue s < order
    · by_cases bad : sValue s = 0 ∨ halfOrder < sValue s
      · obtain ⟨events,u,v,p,q,rp,rq⟩ := same.bad_s h k ha hb left right valid zero range bad
        exact ⟨events,u,v,widen_replay p,widen_replay q,rp,rq⟩
      have rPos : 0 < rValue s := by omega
      have sPos : 0 < sValue s := by omega
      have sBound : sValue s ≤ halfOrder := by omega
      obtain ⟨_,u,ex,runA,doneA,_,_,_,traceA⟩ :=
        h.accepted_observed left fieldA ha alignA key rPos range sPos sBound
      obtain ⟨_,v,ey,runB,doneB,_,_,_,traceB⟩ :=
        k.accepted_observed right fieldB hb alignB keyB (same.signatureR ▸ rPos) (same.signatureR ▸ range)
          (same.signatureS ▸ sPos) (same.signatureS ▸ sBound)
      rw [← accepted_trace_public same h k ha hb traceA traceB] at runB
      exact ⟨ex,u,v,runA,runB,doneA.pc,doneB.pc⟩
    · obtain ⟨events,u,v,p,q,rp,rq⟩ := same.large_r h k ha hb left right valid (by omega)
      exact ⟨events,u,v,widen_replay p,widen_replay q,rp,rq⟩

end Discv5.Imported.Secp256k1Verify.X86_64
