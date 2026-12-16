import ImportedProofs.Discv5PacketEncode.ChildViews
import ImportedProofs.Discv5PacketEncode.ARM64CipherResume
import ImportedProofs.Discv5PacketEncode.ARM64CipherKeep
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame

namespace Discv5.PacketEncode.ARM64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.ARM64.Linked (LinkedSchedule)
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

theorem mask_at_call {s child : State} {targets : Children} {calls : CallWords}
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (fit : ((⟨base,624⟩ : Discv5.Baseline.Region)).Valid)
    (mapped : ∀ q, ((⟨base,624⟩ : Discv5.Baseline.Region)).Contains q → text q)
    (loaded : ImageLoaded base calls s.mem) (mem : child.mem = s.mem)
    (site : MaskSite l f (sitePC base Transfer.ctr.resume) child)
    (prior : MaskReady s.mem l f i a)
    (rights : DataRights l f (fun p => child.mem.canRead p 1 = true) (fun p => child.mem.canWrite p 1 = true))
    (loadedImage : ∀ p, maskImage targets.ctr p → text p)
    (host : MaskPlatform targets.ctr child)
    (stable : ∀ p, (packetScope l f text).protected p → child.mem.isLazyFree p = false)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ (out : State) (events : List wrapperSpecification.Event),
      LinkedSchedule (fun r : CtrRoutine => r.program targets.ctr) peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace targets.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f text).protected child out ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) ∧
      Cursor base calls Transfer.ctr.resume out ∧ out.sp = f.workingSP ∧
      Preserved child out ∧ BodyFrame l f text s.mem out.mem ∧
      Masked out.mem l f i a := by
  have keep : Retained l f text 0 s.mem.read8 child.mem.read8 :=
    ⟨fun q _ _ _ _ => by rw [mem]⟩
  obtain ⟨out,events,run,bound,trace,access,perms,ret,encoded⟩ :=
    mask_parent site w arch sizes (prior.child w sizes keep) rights loadedImage host stable peer tick
  obtain ⟨cursor,stack,retained⟩ := mask_resume w arch fit mapped loaded mem site ret
  have bytes : Retained l f text 3 s.mem.read8 out.mem.read8 := by
    apply retained.memory
    intro q eq
    rw [Memory.read8,Memory.read8,eq]
  exact ⟨out,events,run,bound,trace,access,perms,ret,encoded,cursor,stack,(cipher_preserved ret).1,
    bytes.body_frame w (by decide),prior.masked w sizes bytes encoded⟩

end Discv5.PacketEncode.ARM64
