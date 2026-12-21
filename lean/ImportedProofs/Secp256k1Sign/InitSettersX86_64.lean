import ImportedProofs.Secp256k1Sign.InitTableKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 47000
set_option maxHeartbeats 3900000
attribute [local irreducible] reference nodeId

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {g : TablePlan p}
    {a b : Config} {d z : Fn}

structure TableTrace where
  id : EntryTrace
  key : EntryTrace
  network : EndpointTrace

structure TableStates where
  id : Cpu
  key : Cpu
  network : Cpu

def SetterAccess (g : TablePlan p) (s : Cpu) :=
  ∃ first : EntryLoan g .identity s,
    ∀ u xs, EntryRun first u xs → ∃ second : EntryLoan g .publicEntry (toPublic u),
      ∀ v ys, EntryRun second v ys → Nonempty (EndpointLoan g .endpoint (toEndpoint v))

structure Setters (g : TablePlan p) (s : Cpu) (a : Config) (d : Fn) (v : TableStates)
    (tr : TableTrace) : Prop where
  scalar : a.scalar = some d
  start : IdentitySite f s a d
  identity : ∃ r : EntryLoan g .identity s, EntryRun r v.id tr.id
  compressed : PublicSite f (toPublic v.id) a d
  key : ∃ r : EntryLoan g .publicEntry (toPublic v.id), EntryRun r v.key tr.key
  node : EndpointSite f (toEndpoint v.key) a d
  endpoint : ∃ r : EndpointLoan g .endpoint (toEndpoint v.key), EndpointRun r v.network tr.network
  record : BuildSite f (toBuild v.network) a d

theorem IdentitySite.setters (h : IdentitySite f s a d) (k : IdentitySite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (cfg : Slice (byteView s.mem) f.config 152 a.byte) (other : Slice (byteView t.mem) f.config 152 b.byte)
    (pool : Pool s.mem.read f.pool) (labels : Pool t.mem.read f.pool)
    (left : SetterAccess g s) (right : SetterAccess g t) :
    ∃ u v tr, Setters g s a d u tr ∧ Setters g t b z v tr := by
  obtain ⟨a1,nextL⟩ := left
  obtain ⟨b1,nextR⟩ := right
  obtain ⟨i,j,xs,x,y,keyL,keyR⟩ := h.next_pair k pub pool labels a1 b1
  obtain ⟨a2,lastL⟩ := nextL _ _ x
  obtain ⟨b2,lastR⟩ := nextR _ _ y
  obtain ⟨cfgL,textL⟩ := x.labels cfg pool
  obtain ⟨cfgR,textR⟩ := y.labels other labels
  obtain ⟨m,n,ys,r,q,endpointL,endpointR⟩ := keyL.next_pair keyR pub ok valid textL textR a2 b2
  obtain ⟨a3⟩ := lastL _ _ r
  obtain ⟨b3⟩ := lastR _ _ q
  obtain ⟨u,v,zs,one,two,resultL,resultR⟩ := endpointL.next_pair endpointR pub ok valid
    (r.endpoint cfgL) (q.endpoint cfgR) a3 b3
  exact ⟨⟨i,m,u⟩,⟨j,n,v⟩,⟨xs,ys,zs⟩,
    ⟨ok,h,⟨a1,x⟩,keyL,⟨a2,r⟩,endpointL,⟨a3,one⟩,resultL⟩,
    ⟨valid,k,⟨b1,y⟩,keyR,⟨b2,q⟩,endpointR,⟨b3,two⟩,resultR⟩⟩

end Discv5.Init.X86_64
