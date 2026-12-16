import ImportedProofs.Discv5PacketEncode.ARM64PostHost
import ImportedProofs.Discv5PacketEncode.ARM64MaskLoader
import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep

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

theorem mask_invoke {s : State} {targets : Children} {calls : CallWords}
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (fit : (⟨base,624⟩ : Discv5.Baseline.Region).Valid)
    (mapped : ∀ q, (⟨base,624⟩ : Discv5.Baseline.Region).Contains q → text q)
    (rel : Relocations base targets calls)
    (initial : AtBody base targets calls l f i a text 112 s)
    (prior : MaskReady s.mem l f i a) :
    let t := ctrArgs s
    let child := dispatchTo t (targets.ctr) (sitePC base Transfer.ctr.resume)
    ∀ (_rights : DataRights l f (fun p => child.mem.canRead p 1 = true) (fun p => child.mem.canWrite p 1 = true))
    (_loadedImage : ∀ p, maskImage targets.ctr p → text p)
    (_images : MaskLoader targets.ctr child)
    (_stable : ∀ p, (packetScope l f text).protected p → child.mem.isLazyFree p = false)
    (peer : Peer (packetScope l f text)) (tick : Nat),
    Path base calls s (ctrTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.ctr.disp base targets))] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
    ∃ (out : State) (events : List wrapperSpecification.Event),
      LinkedSchedule (fun r : CtrRoutine => r.program targets.ctr) peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace targets.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f text).protected child out ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) ∧
      Cursor base calls Transfer.ctr.resume out ∧ out.sp = f.workingSP ∧
      AtBody base targets calls l f i a text 117 out ∧
      Preserved s out ∧ BodyFrame l f text s.mem out.mem ∧
      Masked out.mem l f i a := by
  let t := ctrArgs s
  let child := dispatchTo t (targets.ctr) (sitePC base Transfer.ctr.resume)
  have regs := initial.regs
  have sp := initial.stack
  have start := initial.pc
  intro _ _ rights loadedImage images stable peer tick
  obtain ⟨path,jump,site,atPC,live,mem⟩ :=
    ctr_jump (l := l) (f := f) arch rel start regs.dest regs.head sp
  have pushed : Preserved s child := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have host := mask_loaded images atPC live
  obtain ⟨out,events,run,bound,trace,access,perms,ret,encoded,cursor,stack,kept,body,result⟩ :=
    mask_at_call w arch sizes fit mapped start.image mem site prior rights loadedImage host stable peer tick
  have perm : ReturnedRights (packetScope l f text).protected s out :=
    ⟨perms.permissions,perms.materialized⟩
  have recovered := initial.host.after_cipher w perm body
  have resume : AtBody base targets calls l f i a text 117 out :=
    ⟨recovered,cursor,initial.regs.transport (pushed.trans kept),stack⟩
  exact ⟨path,jump,site,out,events,run,bound,trace,access,perms,ret,encoded,cursor,stack,
    resume,pushed.trans kept,body,result⟩

end Discv5.PacketEncode.ARM64
