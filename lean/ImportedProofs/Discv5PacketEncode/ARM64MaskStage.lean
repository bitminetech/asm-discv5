import ImportedProofs.Discv5PacketEncode.ARM64CipherHost
import ImportedProofs.Discv5PacketEncode.ARM64MaskInvoke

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

def MaskExecution (base : BitVec 64) (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : State) (events : List wrapperSpecification.Event) (out : State) : Prop :=
    let t := ctrArgs s
    let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
    Path base calls s (ctrTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.ctr.disp base p))] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
      LinkedSchedule (fun r : CtrRoutine => r.program p.ctr) peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace p.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      ReturnedRights (packetScope l f text).protected child out ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out

theorem mask_stage {origin s : State} {p : Children} {calls : CallWords}
    (w : Workspace l f i text) (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (host : CipherHost p l f text origin) (current : CipherState l f text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls l f i a text 112 s)
    (prior : MaskReady s.mem l f i a) :
    ∃ events out, MaskExecution base p calls l f i a text peer tick s events out ∧
      CipherState l f text origin out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) ∧
      AtBody base p calls l f i a text 117 out ∧
      Preserved s out ∧ BodyFrame l f text s.mem out.mem ∧
      Masked out.mem l f i a := by
  let t := ctrArgs s
  let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
  have before : CipherState l f text origin child :=
    ⟨current.bytes,current.perm,current.stable⟩
  have loc := initial.host.site
  obtain ⟨path,jump,site,out,events,run,bound,trace,access,perms,ret,encoded,_,_,resume,kept,body,result⟩ :=
    mask_invoke w arch sizes loc.valid loc.mapped rel initial prior
      loc.rights host.maskText (host.maskLoad child before) before.stable peer tick
  exact ⟨events,out,⟨path,jump,site,run,bound,trace,access,perms,ret⟩,
    current.after ⟨perms.permissions,perms.materialized⟩ body,
    encoded,resume,kept,body,result⟩

end Discv5.PacketEncode.ARM64
