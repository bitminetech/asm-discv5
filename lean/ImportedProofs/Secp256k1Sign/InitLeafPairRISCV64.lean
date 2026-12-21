import ImportedProofs.Secp256k1Sign.InitLeafPlanRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {a b : Config} {d e : Fn} {one two : StateBytes}

theorem Staging.advance_pair (h : Staging f s) (k : Staging f t)
    (left : ZeroLoan p .stage s) (right : ZeroLoan p .stage t) :
    ∃ u v tr, ZeroRun left 2096 u tr ∧ ZeroRun right 2096 v tr ∧
      KeySite f (evalArgs keyArgs u) ∧ KeySite f (evalArgs keyArgs v) := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k left.view right.view first second
  obtain ⟨pu,next⟩ := h.cleared left.view p.zeroMap p.stage first x
  obtain ⟨pv,otherNext⟩ := k.cleared right.view p.zeroMap p.stage second y
  exact ⟨_,_,tr,⟨u,x,pu,rfl⟩,⟨v,y,pv,rfl⟩,next,otherNext⟩

theorem SecretSite.advance_pair (h : SecretSite f s d) (k : SecretSite f t e)
    (data : Slice s.mem f.config 152 a.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : CopyLoan p .secret s) (right : CopyLoan p .secret t) :
    ∃ u v tr, CopyRun left 32 u tr ∧ CopyRun right 32 v tr ∧
      ExpandSite f (evalArgs decompressArgs u) a d ∧ ExpandSite f (evalArgs decompressArgs v) b e := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k left.view right.view first second
  obtain ⟨pu,next⟩ := h.copy data left.view p.copyMap p.config p.stage p.distinct first x
  obtain ⟨pv,otherNext⟩ := k.copy other right.view p.copyMap p.config p.stage p.distinct second y
  exact ⟨_,_,tr,⟨u,x,pu,rfl⟩,⟨v,y,pv,rfl⟩,next,otherNext⟩

theorem Committing.advance_pair (h : Committing f s a) (k : Committing f t b)
    (left : CopyLoan p .publish s) (right : CopyLoan p .publish t) :
    ∃ u v tr, CopyRun left 2096 u tr ∧ CopyRun right 2096 v tr ∧
      Clearing f (evalArgs clearArgs u) a ∧ Clearing f (evalArgs clearArgs v) b := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k left.view right.view first second
  obtain ⟨pu,next⟩ := h.copy left.view p.copyMap p.stage p.front first x
  obtain ⟨pv,otherNext⟩ := k.copy right.view p.copyMap p.stage p.front second y
  exact ⟨_,_,tr,⟨u,x,pu,rfl⟩,⟨v,y,pv,rfl⟩,next,otherNext⟩

theorem Clearing.advance_pair (h : Clearing f s a) (k : Clearing f t b)
    (left : ZeroLoan p .clear s) (right : ZeroLoan p .clear t) :
    ∃ u v tr, ZeroRun left 243296 u tr ∧ ZeroRun right 243296 v tr ∧
      Settled f (ok.step u) a one 0 ∧ Settled f (ok.step v) b two 0 := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k left.view right.view first second
  obtain ⟨pu,next⟩ := h.zero (before := one) left.view p.zeroMap p.output p.apart first x
  obtain ⟨pv,otherNext⟩ := k.zero (before := two) right.view p.zeroMap p.output p.apart second y
  exact ⟨_,_,tr,⟨u,x,pu,rfl⟩,⟨v,y,pv,rfl⟩,next,otherNext⟩

end Discv5.Init.RISCV64
