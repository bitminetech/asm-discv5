import ImportedProofs.Discv5PacketEncode.X86_64CipherHost
import ImportedProofs.Discv5PacketEncode.X86_64SealInvoke

namespace Discv5.PacketEncode.X86_64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.X86_64.Linked (LinkedSchedule)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.AES128GCMAE.X86_64

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

def SealExecution (base : BitVec 64) (p : Children) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : Cpu) (events : List specification.Event) (out : Cpu) : Prop :=
    let t := gcmArgs s
    let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
    Path base s (gcmTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
      LinkedSchedule (family p.gcm) auth peer tick child events out ∧
      events.length ≤ sealBound i a ∧ SealTrace p.gcm (sitePC base Transfer.gcm.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out

theorem seal_stage {origin s : Cpu} {p : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority} {g : Discv5.Copy.X86_64.Grants}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (canon : ∀ j, canonical (sitePC base j) = true)
    (host : CipherHost p auth l f text origin) (current : CipherState text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls g l f i a text 134 s)
    (tail : TailPointer s l f i a)
    (prior : SealReady (byteView s.mem) l f i a)
    (used : i.flag ≠ 1) :
    ∃ events out, SealExecution base p auth l f i a text peer tick s events out ∧
      CipherState text origin out ∧
      EncodedByteList (byteView out.mem) f.ciphertext.base (cipherList i a) ∧
      AtBody base p calls g l f i a text 140 out ∧ TailPointer out l f i a ∧
      Preserved s out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      PacketPrefix (byteView out.mem) l i a := by
  let t := gcmArgs s
  let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
  have before : CipherState text origin child := by
    apply current.call w arch initial.stack
    exact (gcm_jump (l := l) (f := f) arch rel initial.pc host.sealEntry
      initial.regs.key initial.regs.head initial.regs.message initial.stack).2.2.2.2.2
  have loc := initial.host.site
  obtain ⟨path,jump,site,out,events,run,bound,trace,access,ret,encoded,_,_,resume,ptr,kept,body,result⟩ :=
    seal_invoke w arch sizes loc.valid loc.mapped rel host.sealEntry initial tail (canon _) prior used
      host.rights host.sealText (host.sealLoad child before) peer tick
  exact ⟨events,out,⟨path,jump,site,run,bound,trace,access,ret⟩,
    current.advance body.toReturnFrame,
    encoded,resume,ptr,kept,body,result⟩

end Discv5.PacketEncode.X86_64
