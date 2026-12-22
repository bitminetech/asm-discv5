import ImportedProofs.Secp256k1Sign.InitSupplierPoint
import Proofs.Secp256k1Decompress.X86Equal

namespace Discv5.Init.X86_64.Expand

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1
open Crypto.Secp256k1.Decompress.X86_64

set_option maxRecDepth 22500
set_option maxHeartbeats 6400000

attribute [local irreducible] LiftX.lift inputBytes liftedEntry affineEntry serialized

/-- Specialize the supplier's paired execution to a key produced by Init.
Keep both postconditions and the length bound on the same transcript. -/
theorem paired_valid {base : BitVec 64} {s t : Cpu} {authS authT : Authority} {point : PointMul.Point}
    (left : Invocation base authS s) (right : Invocation base authT t) (same : SamePublic s t)
    (ok : LiftX.lift (inputBytes s) = some point) :
    ∃ u v events, LinkedReplay (family base) authS s events (execute leave u) ∧
      LinkedReplay (family base) authT t events (execute leave v) ∧
      Finished base s u ∧ Finished base t v ∧ events.length ≤ stepBound := by
  obtain ⟨u,p,liftA,obsA,x⟩ := left.run_lift
  obtain ⟨v,q,liftB,obsB,y⟩ := right.run_lift
  obtain ⟨testA,d⟩ := left.test_lift liftA x
  obtain ⟨testB,e⟩ := right.test_lift liftB y
  have frontA := liftA.append testA
  have frontB := liftB.append testB
  rw [lift_public left right same,lift_run_public left right same obsA obsB,gate_public same x y] at frontA
  have yes : LiftX.lift (inputBytes t) = some point := by rw [← same.bytes,ok]
  have callA := left.affine_invocation frontA d ok
  have callB := right.affine_invocation frontB e yes
  have entry := affine_same same (left.affine_ready d ok).1 (right.affine_ready e yes).1
  obtain ⟨a,b,tr,runA,runB,m,n,mid,power,shape⟩ := callA.execute_pair_transcript callB entry
  have midA := (frontA.append (left.affine_path frontA d ok)).append (embed_affine runA)
  have midB := (frontB.append (right.affine_path frontB e yes)).append (embed_affine runB)
  have prior := left.converted d ok callA m
  have next := right.converted e yes callB n
  obtain ⟨writeA,r⟩ := left.write_output midA ok prior
  obtain ⟨writeB,z⟩ := right.write_output midB yes next
  have endA := midA.append writeA
  have endB := midB.append writeB
  have path := endA.append (left.exit_path endA r).1
  have last := leave_public left right same endA endB r z
  rw [edge_public same d e ok yes,serialize_public left right same midA midB prior next,last] at path
  have count : tr.length ≤ affineBound := by
    rw [shape]
    exact PointAffine.X86_64.transcript_bound _ _ power
  have h := obsB.bound
  have k := fixed_bound t v (tested v) b (serialized b)
  refine ⟨_,_,_,path,endB.append (right.exit_path endB z).1,
    ⟨r,(left.exit_path endA r).2⟩,⟨z,(right.exit_path endB z).2⟩,?_⟩
  simp only [List.length_append,stepBound]
  omega

end Discv5.Init.X86_64.Expand
