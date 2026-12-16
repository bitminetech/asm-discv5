import ImportedProofs.Discv5PacketEncode.ARM64CipherHost
import ImportedProofs.Discv5PacketEncode.ARM64SealInvoke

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

def SealExecution (base : BitVec 64) (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : State) (events : List specification.Event) (out : State) : Prop :=
    let t := gcmArgs s
    let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
    Path base calls s (gcmTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.gcm.disp base p))] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
      LinkedSchedule (imageAt p.gcm) peer tick child events out ∧
      events.length ≤ sealBound i a ∧ SealTrace p.gcm (sitePC base Transfer.gcm.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f text).protected child out ∧
      CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out

theorem seal_stage {origin s : State} {p : Children} {calls : CallWords}
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (host : CipherHost p l f text origin) (current : CipherState l f text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls l f i a text 136 s)
    (tail : TailPointer s l f i a)
    (prior : SealReady s.mem l f i a)
    (used : i.flag ≠ 1) :
    ∃ events out, SealExecution base p calls l f i a text peer tick s events out ∧
      CipherState l f text origin out ∧
      EncodedByteList out.mem f.ciphertext.base (cipherList i a) ∧
      AtBody base p calls l f i a text 142 out ∧ TailPointer out l f i a ∧
      Preserved s out ∧ BodyFrame l f text s.mem out.mem ∧
      PacketPrefix out.mem l i a := by
  let t := gcmArgs s
  let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
  have before : CipherState l f text origin child :=
    ⟨current.bytes,current.perm,current.stable⟩
  have loc := initial.host.site
  obtain ⟨path,jump,site,out,events,run,bound,trace,access,perms,ret,encoded,_,_,resume,ptr,kept,body,result⟩ :=
    seal_invoke w arch sizes loc.valid loc.mapped rel initial tail prior used
      loc.rights host.sealText (host.sealLoad child before) before.stable peer tick
  exact ⟨events,out,⟨path,jump,site,run,bound,trace,access,perms,ret⟩,
    current.after ⟨perms.permissions,perms.materialized⟩ body,
    encoded,resume,ptr,kept,body,result⟩

end Discv5.PacketEncode.ARM64
