import ImportedProofs.Secp256k1Sign.InitLeafPlanX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.Change (StateBytes)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config} {d e : Fn} {one two : StateBytes}

theorem Staging.advance_pair (h : Staging f s) (k : Staging f t)
    (left : ZeroLoan p .stage s) (right : ZeroLoan p .stage t) :
    ∃ u v tr, ZeroRun left 2096 u tr ∧ ZeroRun right 2096 v tr ∧
      KeySite f (execute keyArgs u) ∧ KeySite f (execute keyArgs v) := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.cleared first x,
    k.cleared second y⟩

theorem SecretSite.advance_pair (h : SecretSite f s d) (k : SecretSite f t e)
    (data : Slice (byteView s.mem) f.config 152 a.byte) (other : Slice (byteView t.mem) f.config 152 b.byte)
    (left : CopyLoan p .secret s) (right : CopyLoan p .secret t) :
    ∃ u v tr, CopyRun left 32 u tr ∧ CopyRun right 32 v tr ∧
      ExpandSite f (execute decompressArgs u) a d ∧ ExpandSite f (execute decompressArgs v) b e := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.copy data p.config p.space.stage first x,
    k.copy other p.config p.space.stage second y⟩

theorem Committing.advance_pair (h : Committing f s a) (k : Committing f t b)
    (left : CopyLoan p .publish s) (right : CopyLoan p .publish t) :
    ∃ u v tr, CopyRun left 2096 u tr ∧ CopyRun right 2096 v tr ∧
      Clearing f (execute clearArgs u) a ∧ Clearing f (execute clearArgs v) b := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.copy p.space.stage first x,
    k.copy p.space.stage second y⟩

theorem Clearing.advance_pair (h : Clearing f s a) (k : Clearing f t b)
    (left : ZeroLoan p .clear s) (right : ZeroLoan p .clear t) :
    ∃ u v tr, ZeroRun left 243296 u tr ∧ ZeroRun right 243296 v tr ∧
      Settled f (execute ok u) a one 0 ∧ Settled f (execute ok v) b two 0 := by
  have first := left.entry h.sitePC
  have second := right.entry k.sitePC
  obtain ⟨u,v,tr,x,y⟩ := h.pair k first second
  exact ⟨u,v,tr,x,y,h.zero p.output first x,
    k.zero p.output second y⟩

end Discv5.Init.X86_64
