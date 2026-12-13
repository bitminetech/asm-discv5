import ImportedProofs.Secp256k1Verify.RISCV64.PublicAccepted
import ImportedProofs.Secp256k1Verify.RISCV64.UserComplete

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (view_scoped view_octets view_rights replay_transport)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private theorem CurveConstants.in_view {s : CPU} (curve : CurveConstants s) : CurveConstants (borrowedView s) :=
  ⟨curve.orderValue,curve.orderInverse,curve.orderOne,curve.orderR2,curve.orderExponent,
    curve.halfOrderValue,curve.gx,curve.gy,curve.fieldOne,curve.b3,curve.affineExponent,
    curve.fieldModulus,curve.fieldInverse,curve.fieldRadixSquare⟩

private theorem paired_owned {s t : CPU} (same : SamePublic s t) (h : CallableEntry s) (k : CallableEntry t)
    (left : CurveConstants s) (right : CurveConstants t) :
    ∃ events a b, Replay (images s.pc) s events a ∧ Replay (images t.pc) t events b ∧
      a.pc = s.reg 1 ∧ b.pc = t.reg 1 ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope s) (memoryEvent x)) ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope t) (memoryEvent x)) := by
  obtain ⟨events,_,_,p,q,pcA,pcB⟩ := same.in_view.serial h.in_view k.in_view left.in_view right.in_view
  have ownedA := p.borrowed_accesses (view_scoped (scope s) s)
  have ownedB := q.borrowed_accesses (view_scoped (scope t) t)
  obtain ⟨a,actualA,agreeA⟩ := replay_transport p (view_octets (scope s) s) (view_rights (scope s) s)
  obtain ⟨b,actualB,agreeB⟩ := replay_transport q (view_octets (scope t) t) (view_rights (scope t) t)
  exact ⟨events,a,b,actualA,actualB,agreeA.pc.symm.trans pcA,agreeB.pc.symm.trans pcB,ownedA,ownedB⟩

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out,events,native,result,budget,reports⟩ := c.completed env
    refine ⟨out,events,native,budget,result,?_⟩
    intro e member a hit
    obtain ⟨nativeAccess,looked,rfl⟩ := List.mem_map.mp hit
    obtain ⟨logical,glanced,actual⟩ := List.mem_flatMap.mp looked
    exact reports e member logical glanced nativeAccess actual
  · intro base a b envA envB same _
    obtain ⟨events,_,_,p,q,pcA,pcB,ownA,ownB⟩ := paired_owned same a.entry b.entry a.constants b.constants
    obtain ⟨u,left,_⟩ := a.toCall.run_user envA p pcA ownA
    obtain ⟨v,right,_⟩ := b.toCall.run_user envB q pcB ownB
    exact ⟨u,v,events,events.length,⟨left,rfl⟩,⟨right,rfl⟩⟩
  · intro _ _ _ _ _ _ _ checked
    exact checked.1

end Discv5.Imported.Secp256k1Verify.RISCV64

namespace RISCV64.crypto_secp256k1_verify

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Verify.RISCV64.baseline_equal

end RISCV64.crypto_secp256k1_verify
