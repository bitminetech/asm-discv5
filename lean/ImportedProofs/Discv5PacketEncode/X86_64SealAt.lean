import ImportedProofs.Discv5PacketEncode.ChildViews
import ImportedProofs.Discv5PacketEncode.X86_64CipherResume
import ImportedProofs.Discv5PacketEncode.X86_64CipherKeep
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame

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

theorem seal_at_call {s child : Cpu} {targets : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (fit : ((⟨base,extent⟩ : Discv5.Baseline.Region)).Valid)
    (mapped : ∀ q, ((⟨base,extent⟩ : Discv5.Baseline.Region)).Contains q → text q)
    (loaded : ImageLoaded base calls s.mem)
    (mem : ∀ q, offLink s q → child.mem.read q = s.mem.read q) (sp : s.regs.rsp = f.workingSP)
    (site : SealSite l f (sitePC base Transfer.gcm.resume) child)
    (prior : SealReady (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loadedImage : ∀ p, sealImage targets.gcm p → text p)
    (host : SealPlatform targets.gcm auth child)
    (used : i.flag ≠ 1)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ (out : Cpu) (events : List specification.Event),
      LinkedSchedule (family targets.gcm) auth peer tick child events out ∧
      events.length ≤ sealBound i a ∧ SealTrace targets.gcm (sitePC base Transfer.gcm.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out ∧
      EncodedByteList (byteView out.mem) f.ciphertext.base (cipherList i a) ∧
      Cursor base calls Transfer.gcm.resume out ∧ out.regs.rsp = f.workingSP ∧
      Preserved child out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      PacketPrefix (byteView out.mem) l i a := by
  have keep : Retained l f text 0 (byteView s.mem).read8 (byteView child.mem).read8 :=
    ⟨fun q _ _ link _ => mem q (away_link w.stack arch sp q link)⟩
  obtain ⟨out,events,run,bound,trace,access,ret,encoded⟩ :=
    seal_parent site w arch sizes (prior.child w sizes keep) rights loadedImage host used peer tick
  obtain ⟨cursor,stack,retained⟩ := seal_resume w arch fit mapped loaded mem sp site ret
  have bytes : Retained l f text 4 (byteView s.mem).read8 (byteView out.mem).read8 := retained
  exact ⟨out,events,run,bound,trace,access,ret,encoded,cursor,stack,cipher_preserved ret,
    bytes.body_frame w (by decide),prior.toPacketPrefix.retained w sizes bytes⟩

end Discv5.PacketEncode.X86_64
