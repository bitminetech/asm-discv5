import ImportedProofs.Secp256k1Sign.InitTableReturnARM64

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

theorem IdentitySite.positions (h : IdentitySite f s c d) :
    EntryAccess.layout (invoke l f .identity s) =
      ⟨f.target l .identity,f.sp,f.stage,f.back .identity,
        f.pool,2,f.pool + 2,2⟩ := by
  unfold EntryAccess.layout
  have top : (invoke l f .identity s).sp = f.sp := h.sitePC.stack
  have back : (invoke l f .identity s).readReg64 .lr = f.back .identity := h.sitePC.link (l := l)
  change EntryAccess.Layout.mk (f.target l .identity) (invoke l f .identity s).sp (s.readReg64 .x0)
    ((invoke l f .identity s).readReg64 .lr)
    (s.readReg64 .x1) (s.readReg64 .x2).toNat (s.readReg64 .x3) (s.readReg64 .x4).toNat = _
  rw [back,top,h.root,h.key,h.nk,h.value,h.nv]
  rfl

theorem PublicSite.positions (h : PublicSite f s c d) :
    EntryAccess.layout (invoke l f .publicEntry s) =
      ⟨f.target l .publicEntry,f.sp,f.stage,f.back .publicEntry,
        f.pool + 24,9,f.stage + 32,33⟩ := by
  unfold EntryAccess.layout
  have top : (invoke l f .publicEntry s).sp = f.sp := h.sitePC.stack
  have back : (invoke l f .publicEntry s).readReg64 .lr = f.back .publicEntry := h.sitePC.link (l := l)
  change EntryAccess.Layout.mk (f.target l .publicEntry) (invoke l f .publicEntry s).sp (s.readReg64 .x0)
    ((invoke l f .publicEntry s).readReg64 .lr)
    (s.readReg64 .x1) (s.readReg64 .x2).toNat (s.readReg64 .x3) (s.readReg64 .x4).toNat = _
  rw [back,top,h.root,h.key,h.nk,h.value,h.nv]
  rfl

theorem EndpointSite.positions (h : EndpointSite f s c d) :
    EndpointAccess.layout (invoke l f .endpoint s) =
      ⟨f.target l .endpoint,f.sp,f.stage,f.back .endpoint,
        f.config + 80⟩ := by
  unfold EndpointAccess.layout
  have top : (invoke l f .endpoint s).sp = f.sp := h.sitePC.stack
  have back : (invoke l f .endpoint s).readReg64 .lr = f.back .endpoint := h.sitePC.link (l := l)
  change EndpointAccess.Layout.mk (f.target l .endpoint) (invoke l f .endpoint s).sp (s.readReg64 .x0)
    ((invoke l f .endpoint s).readReg64 .lr)
    (s.readReg64 .x1) = _
  rw [back,top,h.root,h.source]

end Discv5.Init.ARM64
