import ImportedProofs.Secp256k1Sign.InitTablePairARM64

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


open Discv5.RecordChange.ARM64

theorem IdentitySite.loan (h : IdentitySite f s c d)
    (pool : Pool s.mem.read8 f.pool)
    (grant : EntryAccess.Grant (invoke l f .identity s).mem (EntryAccess.layout (invoke l f .identity s))) :
    EntryCall (invoke l f .identity s) s.mem ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have same : Same (window (invoke l f .identity s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  apply h.enter pool
  have ready := incoming (s := (invoke l f .identity s)) (root.symm ▸ h.blank.table) (root.symm ▸ same)
  have payload : input (invoke l f .identity s) = idEntry := by
    exact id_payload pool
      h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv)
  have valid : (input (invoke l f .identity s)).Valid := by
    rw [payload]
    exact (show Small idEntry by unfold Small; decide).valid
  exact EntryAccess.establish grant ready valid h.sitePC.live

theorem PublicSite.loan (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read8 f.pool)
    (grant : EntryAccess.Grant (invoke l f .publicEntry s).mem (EntryAccess.layout (invoke l f .publicEntry s))) :
    EntryCall (invoke l f .publicEntry s) s.mem ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have same : Same (window (invoke l f .publicEntry s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  apply h.enter ok pool
  have ready := incoming (s := (invoke l f .publicEntry s)) (root.symm ▸ h.table) (root.symm ▸ same)
  have payload : input (invoke l f .publicEntry s) = publicEntry d := by
    exact secp_payload pool
      h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv) h.table ok same
  have valid : (input (invoke l f .publicEntry s)).Valid := by
    rw [payload]
    exact (base_small ok (publicEntry d) (by simp [Init.base])).valid
  exact EntryAccess.establish grant ready valid h.sitePC.live

theorem EndpointSite.loan (h : EndpointSite f s c d)
    (config : Slice s.mem f.config 152 c.byte)
    (grant : EndpointAccess.Grant (invoke l f .endpoint s).mem (EndpointAccess.layout (invoke l f .endpoint s))) :
    EndpointCall (invoke l f .endpoint s) s.mem ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have same : Same (window (invoke l f .endpoint s).mem.read8 f.stage) (stateAt s.mem f.stage) :=
    fun _ _ => rfl
  apply h.enter config
  have ready := incoming (s := (invoke l f .endpoint s)) (root.symm ▸ h.table) (root.symm ▸ same)
  exact EndpointAccess.establish grant ready h.sitePC.live

end Discv5.Init.ARM64
