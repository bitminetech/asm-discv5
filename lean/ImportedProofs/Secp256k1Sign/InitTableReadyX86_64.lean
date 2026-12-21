import ImportedProofs.Secp256k1Sign.InitTableAccessX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {g : Grants}

theorem IdentitySite.enter (h : IdentitySite f s c d)
    (pool : Pool s.mem.read f.pool)
    (space : Space f) (off : OffLink f f.pool labels.length)
    (entry : Entry g (invoke l f .identity s)) :
    EntryCall g (invoke l f .identity s) (byteView s.mem) ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have same : Same (window (invoke l f .identity s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  refine ⟨entry,incoming (root.symm ▸ h.blank.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  exact id_payload (h.sitePC.pool_kept off pool)
    h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv)

theorem PublicSite.enter (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read f.pool)
    (space : Space f) (off : OffLink f f.pool labels.length)
    (entry : Entry g (invoke l f .publicEntry s)) :
    EntryCall g (invoke l f .publicEntry s) (byteView s.mem) ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have same : Same (window (invoke l f .publicEntry s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  refine ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  exact secp_payload (h.sitePC.pool_kept off pool)
    h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv) h.table ok same

open Discv5.SetEndpoint.X86_64 (endpointRegion family port)

theorem EndpointSite.read (h : EndpointSite f s c d)
    (config : Slice (byteView s.mem) f.config 152 c.byte)
    (off : OffLink f f.config 152)
    : Endpoint (invoke l f .endpoint s).mem.read (endpointRegion (invoke l f .endpoint s)).base
      (family (invoke l f .endpoint s)) (port (invoke l f .endpoint s)) c := by
  have ptr : (endpointRegion (invoke l f .endpoint s)).base = f.config + 80 := h.source
  rw [family,port,ptr,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  have bytes := (h.sitePC.config_kept (l := l) off config).endpoint
  exact ⟨bytes.tag,bytes.number,bytes.bytes⟩

theorem EndpointSite.enter (h : EndpointSite f s c d)
    (config : Slice (byteView s.mem) f.config 152 c.byte)
    (space : Space f) (off : OffLink f f.config 152)
    (entry : SetEndpoint.X86_64.Entry g (invoke l f .endpoint s)) :
    EndpointCall g (invoke l f .endpoint s) (byteView s.mem) ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have same : Same (window (invoke l f .endpoint s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  exact ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),
    endpoint_payload (h.read config off)⟩

end Discv5.Init.X86_64
