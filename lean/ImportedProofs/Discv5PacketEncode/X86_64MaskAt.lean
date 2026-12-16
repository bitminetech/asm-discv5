import ImportedProofs.Discv5PacketEncode.ChildViews
import ImportedProofs.Discv5PacketEncode.X86_64CipherResume
import ImportedProofs.Discv5PacketEncode.X86_64CipherKeep
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame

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

theorem mask_at_call {s child : Cpu} {targets : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (fit : ((⟨base,extent⟩ : Discv5.Baseline.Region)).Valid)
    (mapped : ∀ q, ((⟨base,extent⟩ : Discv5.Baseline.Region)).Contains q → text q)
    (loaded : ImageLoaded base calls s.mem)
    (mem : ∀ q, offLink s q → child.mem.read q = s.mem.read q) (sp : s.regs.rsp = f.workingSP)
    (site : MaskSite l f (sitePC base Transfer.ctr.resume) child)
    (prior : MaskReady (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loadedImage : ∀ p, maskImage targets.ctr p → text p)
    (host : MaskPlatform targets.ctr auth child)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ (out : Cpu) (events : List wrapperSpecification.Event),
      CtrScheduledRun targets.ctr auth peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace targets.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out ∧
      EncodedByteList (byteView out.mem) f.masked.base (maskList i a) ∧
      Cursor base calls Transfer.ctr.resume out ∧ out.regs.rsp = f.workingSP ∧
      Preserved child out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      Masked (byteView out.mem) l f i a := by
  have keep : Retained l f text 0 (byteView s.mem).read8 (byteView child.mem).read8 :=
    ⟨fun q _ _ link _ => mem q (away_link w.stack arch sp q link)⟩
  obtain ⟨out,events,run,bound,trace,access,ret,encoded⟩ :=
    mask_parent site w arch sizes (prior.child w sizes keep) rights loadedImage host peer tick
  obtain ⟨cursor,stack,retained⟩ := mask_resume w arch fit mapped loaded mem sp site ret
  have bytes : Retained l f text 3 (byteView s.mem).read8 (byteView out.mem).read8 := retained
  exact ⟨out,events,run,bound,trace,access,ret,encoded,cursor,stack,cipher_preserved ret,
    bytes.body_frame w (by decide),prior.masked w sizes bytes encoded⟩

end Discv5.PacketEncode.X86_64
