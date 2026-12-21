import ImportedProofs.Secp256k1Sign.InitTablePlanX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {g : TablePlan p} {a b : Config} {d z : Fn}

def toPublic (s : Cpu) := execute publicArgs s

theorem IdentitySite.next_pair (h : IdentitySite f s a d) (k : IdentitySite f t b z)
    (pub : Public a b)
    (cfg : Pool s.mem.read f.pool) (other : Pool t.mem.read f.pool)
    (left : EntryLoan g .identity s) (right : EntryLoan g .identity t) :
    ∃ u v tr, EntryRun left u tr ∧ EntryRun right v tr ∧
      PublicSite f (toPublic u) a d ∧ PublicSite f (toPublic v) b z := by
  have first := h.loan cfg p.space g.pool.link left.grant
  have second := k.loan other p.space g.pool.link right.grant
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub
    first second
  obtain ⟨_,next⟩ := h.returned p.space first x
  obtain ⟨_,again⟩ := k.returned p.space second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,x,bound⟩,
    ⟨k.sitePC,second.entry,y,bound⟩,next,again⟩

def toEndpoint (s : Cpu) := execute endpointArgs s

theorem PublicSite.next_pair (h : PublicSite f s a d) (k : PublicSite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (cfg : Pool s.mem.read f.pool) (other : Pool t.mem.read f.pool)
    (left : EntryLoan g .publicEntry s) (right : EntryLoan g .publicEntry t) :
    ∃ u v tr, EntryRun left u tr ∧ EntryRun right v tr ∧
      EndpointSite f (toEndpoint u) a d ∧ EndpointSite f (toEndpoint v) b z := by
  have first := h.loan ok cfg p.space g.pool.link left.grant
  have second := k.loan valid other p.space g.pool.link right.grant
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub ok valid
    first second
  obtain ⟨_,next⟩ := h.returned ok p.space first x
  obtain ⟨_,again⟩ := k.returned valid p.space second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,x,bound⟩,
    ⟨k.sitePC,second.entry,y,bound⟩,next,again⟩

def toBuild (s : Cpu) := execute buildArgs s

theorem EndpointSite.next_pair (h : EndpointSite f s a d) (k : EndpointSite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (cfg : Slice (byteView s.mem) f.config 152 a.byte) (other : Slice (byteView t.mem) f.config 152 b.byte)
    (left : EndpointLoan g .endpoint s) (right : EndpointLoan g .endpoint t) :
    ∃ u v tr, EndpointRun left u tr ∧ EndpointRun right v tr ∧
      BuildSite f (toBuild u) a d ∧ BuildSite f (toBuild v) b z := by
  have first := h.loan cfg p.space g.config.link left.grant
  have second := k.loan other p.space g.config.link right.grant
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub ok valid
    cfg other g.config.link first second
  obtain ⟨_,next⟩ := h.returned ok p.space first x
  obtain ⟨_,again⟩ := k.returned valid p.space second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,x,bound⟩,
    ⟨k.sitePC,second.entry,y,bound⟩,next,again⟩

end Discv5.Init.X86_64
