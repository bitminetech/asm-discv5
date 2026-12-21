import ImportedProofs.Secp256k1Sign.InitGatePublishRISCV64
import ImportedProofs.Secp256k1Sign.InitReportRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

theorem Hardware.pair {w : Boot g label b} (h : Hardware q) (k : Hardware w)
    (pub : Public a b) :
    ∃ j i ev calls, Followed q j ev calls ∧ Followed w i ev calls := by
  obtain ⟨u,v,y,z,tr,x,r⟩ := h.begin_pair k pub
  have valid := pub.validity
  cases first : a.scalar <;> cases second : b.scalar <;> rw [first,second] at valid
  · obtain ⟨left,one⟩ := x.denied h first
    obtain ⟨right,two⟩ := r.denied k second
    exact ⟨_,_,_,_,⟨left,one⟩,⟨right,two⟩⟩
  · contradiction
  · contradiction
  · obtain ⟨_,_,_,_,_,x1,x2⟩ := x.points r h k pub first second
    obtain ⟨_,_,_,d1,d2⟩ := x1.pair x2 h k
    obtain ⟨_,_,_,s1,s2⟩ := d1.pair d2 h k
    obtain ⟨_,_,_,t1,t2⟩ := s1.pair s2 h k pub
    obtain ⟨_,_,_,r1,r2⟩ := t1.pair t2 h k pub
    exact r1.pair r2 h k pub

theorem Followed.result {j ev calls} (h : Followed q j ev calls) :
    Result q.cpu (j .exit) (returned (j .exit)) a :=
  h.recorded.children.result q.access

theorem Hardware.traces {w : Boot g label b} (h : Hardware q) (k : Hardware w)
    (pub : Public a b) :
    ∃ j i ev calls, Followed q j ev calls ∧ Followed w i ev calls ∧
      observations p.link j a = observations p.link i b ∧
      Result q.cpu (j .exit) (returned (j .exit)) a ∧
      Result w.cpu (i .exit) (returned (i .exit)) b := by
  obtain ⟨j,i,ev,calls,left,right⟩ := h.pair k pub
  exact ⟨j,i,ev,calls,left,right,left.recorded.observations_public right.recorded
    q.access w.access pub,left.result,right.result⟩

end Discv5.Init.RISCV64
