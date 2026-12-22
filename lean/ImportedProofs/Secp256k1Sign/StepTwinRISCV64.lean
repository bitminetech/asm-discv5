import ImportedProofs.Secp256k1Sign.StepRecordedRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L Q M R : Word → Prop} {v x y z w u t' x' v' : CPU} {j : Input}

structure Comparable (P Q : Word → Prop) (l : LinkLayout) (base : Word)
    (s u : CPU) (i j : Input) : Prop where
  call : PublicCall s u i j

theorem SeedLog.same {ops ops' : List Operation} {tr tr' : Option SeedTrace}
    (left : SeedLog L K l base t i x ops tr)
    (right : SeedLog M R l base w j y ops' tr')
    (a : Permit P L K l base s i) (d : Permit Q M R l base u j)
    (h : Survey P l base s t i) (k : Survey Q l base u w j)
    (pub : Comparable P Q l base s u i j) :
    ops = ops' ∧ tr = tr' := by
  have check := pub.call.request.check
  cases left with
  | reject bad =>
    cases right with
    | reject => exact ⟨rfl,rfl⟩
    | send ready => rw [check,ready] at bad; exact (bad rfl).elim
  | @send es _ _ _ _ _ ok first hash =>
    cases right with
    | reject bad => rw [← check,ok] at bad; exact (bad rfl).elim
    | send ready second other =>
      obtain ⟨root,tick,stack⟩ := pub.call.frames a d h k ok
      have equal := hash.same other first.started.frame second.started.frame root tick stack
      refine ⟨?_,congrArg some equal⟩
      have src := (h.approve a.survey ok (a.commit t es h ok).prepare.source).clock
      have dst := (k.approve d.survey ready (d.commit w _ k ready).prepare.source).clock
      have earlier : prior t = prior w := src.prior.trans (pub.call.request.prior.trans dst.prior.symm)
      have later : sample t = sample w := src.sample.trans (pub.call.request.clock.trans dst.sample.symm)
      rw [clockOps,clockOps,timeOps,timeOps,earlier,later]

theorem Recorded.same {r r' : StepTrace}
    (left : Recorded P L K l base s t x v i r)
    (right : Recorded Q M R l base u t' x' v' j r')
    (a : Permit P L K l base s i) (d : Permit Q M R l base u j)
    (pub : Comparable P Q l base s u i j) : r = r' := by
  have request := pub.call.request
  have scan := left.validation.same right.validation request pub.call.offset
  obtain ⟨clock,seed⟩ := left.reseed.same right.reseed a d left.run.survey right.run.survey pub
  have calls := left.issued.exact_targets.trans
    ((same_targets l base request).trans right.issued.exact_targets.symm)
  have status := left.status.trans ((congrArg Verdict.status request.check).trans right.status.symm)
  cases r; cases r'; congr

theorem Permit.together (a : Permit P L K l base s i) (d : Permit Q M R l base u j)
    (pub : Comparable P Q l base s u i j) :
    ∃ t x v t' x' v' tr, Recorded P L K l base s t x v i tr ∧
      Recorded Q M R l base u t' x' v' j tr := by
  obtain ⟨t,x,v,r,left⟩ := a.record
  obtain ⟨t',x',v',r',right⟩ := d.record
  have eq := left.same right a d pub
  subst r'
  exact ⟨_,_,_,_,_,_,_,left,right⟩

end Discv5.Step.RISCV64
