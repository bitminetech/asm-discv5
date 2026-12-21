import ImportedProofs.Secp256k1Sign.InitTableReturnX86_64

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

theorem IdentitySite.positions (h : IdentitySite f s c d) :
    EntryAccess.layout (invoke l f .identity s) =
      ⟨f.target l .identity,f.sp - 8#64,f.stage,f.back .identity,
        f.pool,2,f.pool + 2,2⟩ := by
  unfold EntryAccess.layout
  have top : (invoke l f .identity s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.sitePC.stack
  have back : (invoke l f .identity s).mem.readSize .q (invoke l f .identity s).regs.rsp = f.back .identity := pushed l .identity f s
  change EntryAccess.Layout.mk (f.target l .identity) (invoke l f .identity s).regs.rsp (s.regs.get .rdi)
    ((invoke l f .identity s).mem.readSize .q (invoke l f .identity s).regs.rsp)
    (s.regs.get .rsi) (s.regs.get .rdx).toNat (s.regs.get .rcx) (s.regs.get .r8).toNat = _
  rw [back,top,h.root,h.key,h.nk,h.value,h.nv]
  rfl

theorem PublicSite.positions (h : PublicSite f s c d) :
    EntryAccess.layout (invoke l f .publicEntry s) =
      ⟨f.target l .publicEntry,f.sp - 8#64,f.stage,f.back .publicEntry,
        f.pool + 24,9,f.stage + 32,33⟩ := by
  unfold EntryAccess.layout
  have top : (invoke l f .publicEntry s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.sitePC.stack
  have back : (invoke l f .publicEntry s).mem.readSize .q (invoke l f .publicEntry s).regs.rsp = f.back .publicEntry := pushed l .publicEntry f s
  change EntryAccess.Layout.mk (f.target l .publicEntry) (invoke l f .publicEntry s).regs.rsp (s.regs.get .rdi)
    ((invoke l f .publicEntry s).mem.readSize .q (invoke l f .publicEntry s).regs.rsp)
    (s.regs.get .rsi) (s.regs.get .rdx).toNat (s.regs.get .rcx) (s.regs.get .r8).toNat = _
  rw [back,top,h.root,h.key,h.nk,h.value,h.nv]
  rfl

theorem EndpointSite.positions (h : EndpointSite f s c d) :
    EndpointAccess.layout (invoke l f .endpoint s) =
      ⟨f.target l .endpoint,f.sp - 8#64,f.stage,f.back .endpoint,
        f.config + 80⟩ := by
  unfold EndpointAccess.layout
  have top : (invoke l f .endpoint s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.sitePC.stack
  have back : (invoke l f .endpoint s).mem.readSize .q (invoke l f .endpoint s).regs.rsp = f.back .endpoint := pushed l .endpoint f s
  change EndpointAccess.Layout.mk (f.target l .endpoint) (invoke l f .endpoint s).regs.rsp (s.regs.get .rdi)
    ((invoke l f .endpoint s).mem.readSize .q (invoke l f .endpoint s).regs.rsp)
    (s.regs.get .rsi) = _
  rw [back,top,h.root,h.source]

end Discv5.Init.X86_64
