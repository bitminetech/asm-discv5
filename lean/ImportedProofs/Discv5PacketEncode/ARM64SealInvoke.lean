import ImportedProofs.Discv5PacketEncode.ARM64SealLoader
import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Linked (LinkedSchedule)
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (CtrRoutine NativeReturn literalAddress)
open Crypto.AES128GCMAE.ARM64

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

theorem seal_invoke {s : State} {targets : Children} {calls : CallWords}
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (fit : (⟨base,624⟩ : Discv5.Baseline.Region).Valid)
    (mapped : ∀ q, (⟨base,624⟩ : Discv5.Baseline.Region).Contains q → text q)
    (rel : Relocations base targets calls)
    (start : Cursor base calls 136 s)
    (regs : BodyRegisters s l i a) (sp : s.sp = f.workingSP)
    (prior : SealReady s.mem l f i a)
    (used : i.flag ≠ 1) :
    let t := gcmArgs s
    let child := dispatchTo t (targets.gcm) (sitePC base Transfer.gcm.resume)
    ∀ (_rights : DataRights l f (fun p => child.mem.canRead p 1 = true) (fun p => child.mem.canWrite p 1 = true))
    (_loadedImage : ∀ p, sealImage targets.gcm p → text p)
    (_images : SealLoader targets.gcm child)
    (_stable : ∀ p, (packetScope l f text).protected p → child.mem.isLazyFree p = false)
    (peer : Peer (packetScope l f text)) (tick : Nat),
    Path base calls s (gcmTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.gcm.disp base targets))] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
    ∃ (out : State) (events : List specification.Event),
      LinkedSchedule (imageAt targets.gcm) peer tick child events out ∧
      events.length ≤ sealBound i a ∧ SealTrace targets.gcm (sitePC base Transfer.gcm.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f text).protected child out ∧
      CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out ∧
      EncodedByteList out.mem f.ciphertext.base (cipherList i a) ∧
      Cursor base calls Transfer.gcm.resume out ∧ out.sp = f.workingSP ∧
      Preserved s out ∧ BodyFrame l f text s.mem out.mem ∧
      PacketPrefix out.mem l i a := by
  let t := gcmArgs s
  let child := dispatchTo t (targets.gcm) (sitePC base Transfer.gcm.resume)
  intro _ _ rights loadedImage images stable peer tick
  obtain ⟨path,jump,site,atPC,live,mem⟩ :=
    gcm_jump (l := l) (f := f) arch rel start regs.key regs.head regs.message sp
  have pushed : Preserved s child := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have host := seal_loaded images site atPC live (start.image Transfer.gcm.resume).1
  obtain ⟨out,events,run,bound,trace,access,perms,ret,encoded,cursor,stack,kept,body,result⟩ :=
    seal_at_call w arch sizes fit mapped start.image mem site prior rights loadedImage host stable used peer tick
  exact ⟨path,jump,site,out,events,run,bound,trace,access,perms,ret,encoded,cursor,stack,
    pushed.trans kept,body,result⟩

end Discv5.PacketEncode.ARM64
