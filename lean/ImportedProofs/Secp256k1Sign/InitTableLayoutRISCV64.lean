import ImportedProofs.Secp256k1Sign.InitTableReturnRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}
    {p : Placement} {layout : TranslatedMemory} {m n : RegisterMachine} {base : Address}

open Discv5.RecordChange.RISCV64

theorem IdentitySite.positions (h : IdentitySite f s c d) (v : VirtualState layout m (invoke l f .identity s)) :
    EntryAccess.layout m base =
      ⟨base,f.sp,f.stage,f.back .identity,
        f.pool,2,f.pool + 2,2⟩ := by
  obtain ⟨sp,link⟩ := h.sitePC.native_stack v
  have top : stackPointer m = f.sp := by rw [stackPointer,sp];rfl
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  obtain ⟨addr,sz⟩ := incoming_value v
  have key : (keyLoan m).base = f.pool := (incoming_src v).trans h.key
  have nk : (keyLoan m).size = 2 := congrArg BitVec.toNat ((incoming_len v).trans h.nk)
  change Discv5.LogDistance.RISCV64.link m = _ at link
  rw [EntryAccess.layout,top,root,link,key,nk,addr,h.value,sz,h.nv]
  rfl

theorem PublicSite.positions (h : PublicSite f s c d) (v : VirtualState layout m (invoke l f .publicEntry s)) :
    EntryAccess.layout m base =
      ⟨base,f.sp,f.stage,f.back .publicEntry,
        f.pool + 24,9,f.stage + 32,33⟩ := by
  obtain ⟨sp,link⟩ := h.sitePC.native_stack v
  have top : stackPointer m = f.sp := by rw [stackPointer,sp];rfl
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  obtain ⟨addr,sz⟩ := incoming_value v
  have key : (keyLoan m).base = f.pool + 24 := (incoming_src v).trans h.key
  have nk : (keyLoan m).size = 9 := congrArg BitVec.toNat ((incoming_len v).trans h.nk)
  change Discv5.LogDistance.RISCV64.link m = _ at link
  rw [EntryAccess.layout,top,root,link,key,nk,addr,h.value,sz,h.nv]
  rfl

theorem EndpointSite.positions (h : EndpointSite f s c d) (v : VirtualState layout m (invoke l f .endpoint s)) :
    EndpointAccess.layout m base =
      ⟨base,f.sp,f.stage,f.back .endpoint,
        f.config + 80⟩ := by
  obtain ⟨sp,link⟩ := h.sitePC.native_stack v
  have top : stackPointer m = f.sp := by rw [stackPointer,sp];rfl
  have root : stateAddress m = f.stage := (incoming_dst v).trans h.root
  have addr : SetEndpoint.RISCV64.endpointAddress m = f.config + 80 := (incoming_src v).trans h.source
  change Discv5.LogDistance.RISCV64.link m = _ at link
  rw [EndpointAccess.layout,SetEndpoint.RISCV64.stackPointer,SetEndpoint.RISCV64.stateAddress,top,root,link,addr]

end Discv5.Init.RISCV64
