import ImportedProofs.Secp256k1Sign.InitTablePairX86_64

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

open Discv5.RecordChange.X86_64

theorem IdentitySite.loan (h : IdentitySite f s c d)
    (pool : Pool s.mem.read f.pool)
    (space : Space f) (off : OffLink f f.pool labels.length)
    (grant : EntryAccess.Grant g (invoke l f .identity s).mem (EntryAccess.layout (invoke l f .identity s))) :
    EntryCall g (invoke l f .identity s) (byteView s.mem) ⟨c.seq,[]⟩ [idEntry] c.key := by
  have root : stateAddress (invoke l f .identity s) = f.stage := h.root
  have same : Same (window (invoke l f .identity s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  apply h.enter pool space off
  have ready := incoming (s := (invoke l f .identity s)) (root.symm ▸ h.blank.table) (root.symm ▸ same)
  have payload : input (invoke l f .identity s) = idEntry := by
    exact id_payload (h.sitePC.pool_kept off pool)
      h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv)
  have valid : (input (invoke l f .identity s)).Valid := by
    rw [payload]
    exact (show Small idEntry by unfold Small; decide).valid
  exact EntryAccess.establish grant ready valid h.sitePC.live h.sitePC.direction

theorem PublicSite.loan (h : PublicSite f s c d) (ok : c.scalar = some d)
    (pool : Pool s.mem.read f.pool)
    (space : Space f) (off : OffLink f f.pool labels.length)
    (grant : EntryAccess.Grant g (invoke l f .publicEntry s).mem (EntryAccess.layout (invoke l f .publicEntry s))) :
    EntryCall g (invoke l f .publicEntry s) (byteView s.mem) ⟨c.seq,[idEntry]⟩ [publicEntry d] c.key := by
  have root : stateAddress (invoke l f .publicEntry s) = f.stage := h.root
  have same : Same (window (invoke l f .publicEntry s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  apply h.enter ok pool space off
  have ready := incoming (s := (invoke l f .publicEntry s)) (root.symm ▸ h.table) (root.symm ▸ same)
  have payload : input (invoke l f .publicEntry s) = publicEntry d := by
    exact secp_payload (h.sitePC.pool_kept off pool)
      h.key (congrArg BitVec.toNat h.nk) h.value (congrArg BitVec.toNat h.nv) h.table ok same
  have valid : (input (invoke l f .publicEntry s)).Valid := by
    rw [payload]
    exact (base_small ok (publicEntry d) (by simp [Init.base])).valid
  exact EntryAccess.establish grant ready valid h.sitePC.live h.sitePC.direction

theorem EndpointSite.loan (h : EndpointSite f s c d)
    (config : Slice (byteView s.mem) f.config 152 c.byte)
    (space : Space f) (off : OffLink f f.config 152)
    (grant : EndpointAccess.Grant g (invoke l f .endpoint s).mem (EndpointAccess.layout (invoke l f .endpoint s))) :
    EndpointCall g (invoke l f .endpoint s) (byteView s.mem) ⟨c.seq,[idEntry,publicEntry d]⟩ c.writes c.key := by
  have root : stateAddress (invoke l f .endpoint s) = f.stage := h.root
  have same : Same (window (invoke l f .endpoint s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
    h.sitePC.table_kept space
  apply h.enter config space off
  have ready := incoming (s := (invoke l f .endpoint s)) (root.symm ▸ h.table) (root.symm ▸ same)
  exact EndpointAccess.establish grant ready h.sitePC.live h.sitePC.direction

end Discv5.Init.X86_64
