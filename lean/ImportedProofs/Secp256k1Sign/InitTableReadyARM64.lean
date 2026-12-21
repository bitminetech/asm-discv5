import ImportedProofs.Secp256k1Sign.InitTableAccessARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}


theorem IdentitySite.enter (h : IdentitySite f s c d)
    (pool : Pool s.mem.read8 f.pool)
    (entry : Entry (invoke l f .identity s)) :
    EntryCall (invoke l f .identity s) s.mem ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have same : Same (window (invoke l f .identity s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  refine ⟨entry,incoming (root.symm ▸ h.blank.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  exact id_payload pool
    h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv)

theorem PublicSite.enter (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read8 f.pool)
    (entry : Entry (invoke l f .publicEntry s)) :
    EntryCall (invoke l f .publicEntry s) s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have same : Same (window (invoke l f .publicEntry s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  refine ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),?_⟩
  apply congrArg (fun x => [x])
  exact secp_payload pool
    h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv) h.table ok same

open Discv5.SetEndpoint.ARM64 (endpointRegion family port)

theorem EndpointSite.read (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    : Endpoint (invoke l f .endpoint s).mem.read8 (endpointRegion (invoke l f .endpoint s)).base
      (family (invoke l f .endpoint s)) (port (invoke l f .endpoint s)) c := by
  have ptr : (endpointRegion (invoke l f .endpoint s)).base = f.config + 80 := h.source
  rw [family,port,ptr]
  exact config.endpoint

theorem EndpointSite.enter (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    (entry : SetEndpoint.ARM64.Entry (invoke l f .endpoint s)) :
    EndpointCall (invoke l f .endpoint s) s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have same : Same (window (invoke l f .endpoint s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  exact ⟨entry,incoming (root.symm ▸ h.table) (root.symm ▸ same),
    endpoint_payload (h.read config)⟩

end Discv5.Init.ARM64
