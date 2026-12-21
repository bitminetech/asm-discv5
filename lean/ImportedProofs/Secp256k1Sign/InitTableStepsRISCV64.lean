import ImportedProofs.Secp256k1Sign.InitTablePlanRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordChange.RISCV64 (entry_projection endpoint_projection)

set_option maxRecDepth 46000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {g : TablePlan p} {a b : Config} {d z : Fn}

def toPublic (s : CPU) := evalArgs publicArgs s

theorem IdentitySite.next_pair (h : IdentitySite f s a d) (k : IdentitySite f t b z)
    (pub : Public a b)
    (cfg : Pool s.mem.read8 f.pool) (other : Pool t.mem.read8 f.pool)
    (left : EntryLoan g .identity s) (right : EntryLoan g .identity t) :
    ∃ u v tr, EntryRun left u tr ∧ EntryRun right v tr ∧
      PublicSite f (toPublic u) a d ∧ PublicSite f (toPublic v) b z := by
  have first := h.loan cfg g.map left.view left.grant rfl left.platform
  have second := k.loan other g.map right.view right.grant rfl right.platform
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub left.view right.view
    first second
  have one := entry_projection first.entry x left.view
  have two := entry_projection second.entry y right.view
  obtain ⟨_,next⟩ := h.returned g.map left.view one.mapped left.outside first x
  obtain ⟨_,again⟩ := k.returned g.map right.view two.mapped right.outside second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,⟨u,x,one,rfl⟩,bound⟩,
    ⟨k.sitePC,second.entry,⟨v,y,two,rfl⟩,bound⟩,next,again⟩

def toEndpoint (s : CPU) := evalArgs endpointArgs s

theorem PublicSite.next_pair (h : PublicSite f s a d) (k : PublicSite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (cfg : Pool s.mem.read8 f.pool) (other : Pool t.mem.read8 f.pool)
    (left : EntryLoan g .publicEntry s) (right : EntryLoan g .publicEntry t) :
    ∃ u v tr, EntryRun left u tr ∧ EntryRun right v tr ∧
      EndpointSite f (toEndpoint u) a d ∧ EndpointSite f (toEndpoint v) b z := by
  have first := h.loan ok cfg g.map left.view left.grant rfl left.platform
  have second := k.loan valid other g.map right.view right.grant rfl right.platform
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub ok valid left.view right.view
    first second
  have one := entry_projection first.entry x left.view
  have two := entry_projection second.entry y right.view
  obtain ⟨_,next⟩ := h.returned ok g.map left.view one.mapped left.outside first x
  obtain ⟨_,again⟩ := k.returned valid g.map right.view two.mapped right.outside second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,⟨u,x,one,rfl⟩,bound⟩,
    ⟨k.sitePC,second.entry,⟨v,y,two,rfl⟩,bound⟩,next,again⟩

def toBuild (s : CPU) := evalArgs buildArgs s

theorem EndpointSite.next_pair (h : EndpointSite f s a d) (k : EndpointSite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (cfg : Slice s.mem f.config 152 a.byte) (other : Slice t.mem f.config 152 b.byte)
    (left : EndpointLoan g .endpoint s) (right : EndpointLoan g .endpoint t) :
    ∃ u v tr, EndpointRun left u tr ∧ EndpointRun right v tr ∧
      BuildSite f (toBuild u) a d ∧ BuildSite f (toBuild v) b z := by
  have first := h.loan cfg g.map left.view left.grant rfl left.platform
  have second := k.loan other g.map right.view right.grant rfl right.platform
  obtain ⟨u,v,tr,x,y,bound,_⟩ := h.pair k pub ok valid left.view right.view
    cfg other g.map first second
  have one := endpoint_projection first.entry x left.view
  have two := endpoint_projection second.entry y right.view
  obtain ⟨_,next⟩ := h.returned ok g.map left.view one.mapped left.outside first x
  obtain ⟨_,again⟩ := k.returned valid g.map right.view two.mapped right.outside second y
  exact ⟨_,_,tr,⟨h.sitePC,first.entry,⟨u,x,one,rfl⟩,bound⟩,
    ⟨k.sitePC,second.entry,⟨v,y,two,rfl⟩,bound⟩,next,again⟩

end Discv5.Init.RISCV64
