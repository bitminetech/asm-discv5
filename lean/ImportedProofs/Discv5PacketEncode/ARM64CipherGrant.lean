import ImportedProofs.Discv5PacketEncode.ARM64CipherImages
import ImportedProofs.Discv5PacketEncode.ARM64CipherPeer

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

section Mask
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64


structure MaskPlatform (base : BitVec 64) (cpu : Arm64.State) : Prop where
  pc : cpu.pc = CtrRoutine.wrapper.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem

theorem mask_entry {s : Arm64.State} {link : BitVec 64} {image : BitVec 64 → Prop}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, maskImage base p → image p)
    (host : MaskPlatform base s) :
    let loan := wrapperScope base s 520 520
    ∃ call : WrapperInvocation base, call.cpu = { s with mem := viewMemory loan s.mem } ∧
      call.inputExtent = 520 ∧ call.outputExtent = 520 ∧
      MaskArguments call i a ∧ MaskSite l f link call.cpu ∧
      Delegation (packetScope l f image) call.scope := by
  let loan := wrapperScope base s 520 520
  let child : Arm64.State := { s with mem := viewMemory loan s.mem }
  have here : MaskSite l f link child := ⟨site.stack,site.link,site.arg0,site.arg1,site.arg2,site.arg3⟩
  obtain ⟨code,literals⟩ := mask_images (s := s) host.code host.literals
  have checked : MaskHost base child :=
    ⟨host.pc,host.live,code,literals,narrow_scoped loan s.mem⟩
  have placed := mask_placement here w arch sizes (data.narrow loan)
    (mask_grants base site w arch rights) checked
  obtain ⟨call,state,n,k,params⟩ :=
    mask_call sizes placed (data.narrow loan) here.arg0 here.arg1 here.arg2 here.arg3
  have atCall : MaskSite l f link call.cpu := by rw [state]; exact here
  exact ⟨call,state,n,k,params,atCall,
    mask_delegation call atCall w arch loaded n k⟩

end Mask

section Seal
open Arm64
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64


structure SealPlatform (base : BitVec 64) (cpu : Arm64.State) : Prop where
  pc : cpu.pc = base
  live : cpu.status = .Running
  images : CodeLoaded base cpu.mem
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0

theorem seal_entry {s : Arm64.State} {link : BitVec 64} {image : BitVec 64 → Prop}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : SealData s.mem l f i a)
    (rights : DataRights l f (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true))
    (loaded : ∀ p, sealImage base p → image p)
    (host : SealPlatform base s) :
    let loan := scope base s l.message.bytes 536 1304
    ∃ call : Invocation base, call.cpu = { s with mem := viewMemory loan s.mem } ∧
      call.inputExtent = l.message.bytes ∧ call.aadExtent = 536 ∧ call.outputExtent = 1304 ∧
      SealArguments call l i a ∧ SealSite l f link call.cpu ∧
      Delegation (packetScope l f image) call.scope := by
  let loan := scope base s l.message.bytes 536 1304
  let child : Arm64.State := { s with mem := viewMemory loan s.mem }
  have here : SealSite l f link child := ⟨site.stack,site.link,site.arg0,site.arg1,site.arg2,site.arg3,site.arg4⟩
  have checked : SealHost base child l :=
    ⟨host.pc,host.live,seal_images (l := l) (s := s) host.images,host.linkAligned,narrow_scoped loan s.mem⟩
  have placed := seal_placement here w arch loaded
    (seal_grants base site w arch rights) checked
  obtain ⟨call,state,n,m,k,params⟩ :=
    seal_call w.valid sizes placed (data.narrow loan) here.arg0 here.arg1 here.arg2 here.arg3 here.arg4
  have atCall : SealSite l f link call.cpu := by rw [state]; exact here
  exact ⟨call,state,n,m,k,params,atCall,
    seal_delegation call atCall w arch loaded n m k⟩

end Seal

end Discv5.PacketEncode.ARM64
