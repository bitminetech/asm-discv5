import ImportedProofs.Secp256k1Sign.StepRecordedX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {K L Q M R : Word → Prop} {v x y z w u t' x' v' : Cpu} {j : Input}

structure Comparable (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s u : Cpu) (i j : Input) : Prop where
  call : PublicCall s u i j
  digest : ∀ t w es, Survey P l A base s t i → Survey Q l A base u w j →
    i.check = .ready es → SameHashCode l base t w

theorem SeedLog.same {ops ops' : List Instr} {tr tr' : Option SeedTrace}
    (left : SeedLog L K l A base t i x ops tr)
    (right : SeedLog M R l A base w j y ops' tr')
    (a : Permit P L K l A base s i) (d : Permit Q M R l A base u j)
    (h : Survey P l A base s t i) (k : Survey Q l A base u w j)
    (pub : Comparable P Q l A base s u i j) :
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
      have equal := hash.same other first.started.frame second.started.frame root tick stack (pub.digest _ _ _ h k ok)
      refine ⟨?_,congrArg some equal⟩
      rfl

theorem Recorded.same {r r' : StepTrace}
    (left : Recorded P L K l A base s t x v i r)
    (right : Recorded Q M R l A base u t' x' v' j r')
    (a : Permit P L K l A base s i) (d : Permit Q M R l A base u j)
    (pub : Comparable P Q l A base s u i j) : r = r' := by
  have request := pub.call.request
  have scan := left.validation.same right.validation request pub.call.offset
  obtain ⟨clock,seed⟩ := left.reseed.same right.reseed a d left.run.survey right.run.survey pub
  have calls := left.issued.exact_targets.trans
    ((same_targets l base request).trans right.issued.exact_targets.symm)
  have status := left.status.trans ((congrArg Verdict.status request.check).trans right.status.symm)
  cases r; cases r'; congr

theorem Permit.together (a : Permit P L K l A base s i) (d : Permit Q M R l A base u j)
    (pub : Comparable P Q l A base s u i j) :
    ∃ t x v t' x' v' tr, Recorded P L K l A base s t x v i tr ∧
      Recorded Q M R l A base u t' x' v' j tr := by
  obtain ⟨t,x,v,r,left⟩ := a.record
  obtain ⟨t',x',v',r',right⟩ := d.record
  have eq := left.same right a d pub
  subst r'
  exact ⟨_,_,_,_,_,_,_,left,right⟩

end Discv5.Step.X86_64
