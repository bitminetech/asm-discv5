import ImportedProofs.Secp256k1Sign.InitLeafPlanARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

variable {s t : State} {f : Frame} {p : LeafPlan f} {a b : Config} {d e : Fn} {one two : StateBytes}

theorem Staging.advance_pair (h : Staging f s) (k : Staging f t)
    (left : ZeroLoan p .stage s) (right : ZeroLoan p .stage t) :
    ∃ u v tr, ZeroRun left 2096 u tr ∧ ZeroRun right 2096 v tr ∧
      KeySite f (runDecoded keyArgs u) ∧ KeySite f (runDecoded keyArgs v) := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.cleared first x,
    k.cleared second y⟩

theorem SecretSite.advance_pair (h : SecretSite f s d) (k : SecretSite f t e)
    (data : Slice s.mem f.config 152 a.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : CopyLoan p .secret s) (right : CopyLoan p .secret t) :
    ∃ u v tr, CopyRun left 32 u tr ∧ CopyRun right 32 v tr ∧
      ExpandSite f (runDecoded decompressArgs u) a d ∧ ExpandSite f (runDecoded decompressArgs v) b e := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.copy data first x,
    k.copy other second y⟩

theorem Committing.advance_pair (h : Committing f s a) (k : Committing f t b)
    (left : CopyLoan p .publish s) (right : CopyLoan p .publish t) :
    ∃ u v tr, CopyRun left 2096 u tr ∧ CopyRun right 2096 v tr ∧
      Clearing f (runDecoded clearArgs u) a ∧ Clearing f (runDecoded clearArgs v) b := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.copy first x,
    k.copy second y⟩

theorem Clearing.advance_pair (h : Clearing f s a) (k : Clearing f t b)
    (left : ZeroLoan p .clear s) (right : ZeroLoan p .clear t) :
    ∃ u v tr, ZeroRun left 243296 u tr ∧ ZeroRun right 243296 v tr ∧
      Settled f (runDecoded ok u) a one 0 ∧ Settled f (runDecoded ok v) b two 0 := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.zero first x,
    k.zero second y⟩

end Discv5.Init.ARM64
