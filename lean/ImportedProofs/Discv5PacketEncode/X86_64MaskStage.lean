import ImportedProofs.Discv5PacketEncode.X86_64CipherHost
import ImportedProofs.Discv5PacketEncode.X86_64MaskInvoke

namespace Discv5.PacketEncode.X86_64
open EthLibPacket.Networking.Discv5
open Crypto.Baseline (CallAccess DataRace)
open Crypto.X86_64.Linked (LinkedSchedule)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.X86_64

open Crypto.Poly1305.X86_64 (Readable Writable)

set_option maxRecDepth 35000
set_option maxHeartbeats 3800000

variable {base : BitVec 64} {l : Layout} {i : Input} {a : Authdata}
  {f : Discv5.PacketEncode.Frame} {text : BitVec 64 → Prop}

def MaskExecution (base : BitVec 64) (p : Children) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : BitVec 64 → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : Cpu) (events : List wrapperSpecification.Event) (out : Cpu) : Prop :=
    let t := ctrArgs s
    let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
    Path base s (ctrTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
      CtrScheduledRun p.ctr auth peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace p.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out

theorem mask_stage {origin s : Cpu} {p : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority} {g : Discv5.Copy.X86_64.Grants}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (canon : ∀ j, canonical (sitePC base j) = true)
    (host : CipherHost p auth l f text origin) (current : CipherState text origin s)
    (peer : Peer (packetScope l f text)) (tick : Nat)
    (initial : AtBody base p calls g l f i a text 110 s)
    (prior : MaskReady (byteView s.mem) l f i a) :
    ∃ events out, MaskExecution base p auth l f i a text peer tick s events out ∧
      CipherState text origin out ∧
      EncodedByteList (byteView out.mem) f.masked.base (maskList i a) ∧
      AtBody base p calls g l f i a text 115 out ∧
      Preserved s out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      Masked (byteView out.mem) l f i a := by
  let t := ctrArgs s
  let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
  have before : CipherState text origin child := by
    apply current.call w arch initial.stack
    exact (ctr_jump (l := l) (f := f) arch rel initial.pc host.maskEntry
      initial.regs.dest initial.regs.head initial.stack).2.2.2.2.2
  have loc := initial.host.site
  obtain ⟨path,jump,site,out,events,run,bound,trace,access,ret,encoded,_,_,resume,kept,body,result⟩ :=
    mask_invoke w arch sizes loc.valid loc.mapped rel host.maskEntry initial (canon _) prior
      host.rights host.maskText (host.maskLoad child before) peer tick
  exact ⟨events,out,⟨path,jump,site,run,bound,trace,access,ret⟩,
    current.advance body.toReturnFrame,
    encoded,resume,kept,body,result⟩

end Discv5.PacketEncode.X86_64
