import ImportedProofs.Discv5PacketEncode.X86_64PostHost
import ImportedProofs.Discv5PacketEncode.X86_64SealLoader
import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep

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

theorem seal_invoke {s : Cpu} {targets : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority} {g : Discv5.Copy.X86_64.Grants}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (fit : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid)
    (mapped : ∀ q, (⟨base,extent⟩ : Discv5.Baseline.Region).Contains q → text q)
    (rel : Relocations base targets calls)
    (allowed : canonical targets.gcm = true)
    (initial : AtBody base targets calls g l f i a text 134 s)
    (tail : TailPointer s l f i a)
    (canonicalRet : canonical (sitePC base Transfer.gcm.resume) = true)
    (prior : SealReady (byteView s.mem) l f i a)
    (used : i.flag ≠ 1) :
    let t := gcmArgs s
    let child := dispatchTo t (targets.gcm) (sitePC base Transfer.gcm.resume)
    ∀ (_rights : DataRights l f (Readable auth) (Writable auth))
    (_loadedImage : ∀ p, sealImage targets.gcm p → text p)
    (_images : SealLoader targets.gcm auth child)
    (peer : Peer (packetScope l f text)) (tick : Nat),
    Path base s (gcmTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.gcm.disp base targets)),5⟩)] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
    ∃ (out : Cpu) (events : List specification.Event),
      LinkedSchedule (family targets.gcm) auth peer tick child events out ∧
      events.length ≤ sealBound i a ∧ SealTrace targets.gcm (sitePC base Transfer.gcm.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.gcm f.ciphertext child out ∧
      EncodedByteList (byteView out.mem) f.ciphertext.base (cipherList i a) ∧
      Cursor base calls Transfer.gcm.resume out ∧ out.regs.rsp = f.workingSP ∧
      AtBody base targets calls g l f i a text 140 out ∧ TailPointer out l f i a ∧
      Preserved s out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      PacketPrefix (byteView out.mem) l i a := by
  let t := gcmArgs s
  let child := dispatchTo t (targets.gcm) (sitePC base Transfer.gcm.resume)
  have regs := initial.regs
  have sp := initial.stack
  have start := initial.pc
  have direction := initial.host.copy.direction
  intro _ _ rights loadedImage images peer tick
  obtain ⟨path,jump,site,atPC,live,mem⟩ :=
    gcm_jump (l := l) (f := f) arch rel start allowed regs.key regs.head regs.message sp
  have pushed : Preserved s child := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have host := seal_loaded images site atPC live canonicalRet direction
  obtain ⟨out,events,run,bound,trace,access,ret,encoded,cursor,stack,kept,body,result⟩ :=
    seal_at_call w arch sizes fit mapped start.image mem sp site prior rights loadedImage host used peer tick
  have direction' : out.flags.df = s.flags.df := cipher_direction (s := child) ret
  have recovered := initial.host.after_cipher direction' body.toReturnFrame
  have resume : AtBody base targets calls g l f i a text 140 out :=
    ⟨recovered,cursor,initial.regs.transport (pushed.trans kept),stack,
     initial.lengths.transport body arch initial.stack stack⟩
  have ptr' := tail.transport body arch initial.stack stack
  exact ⟨path,jump,site,out,events,run,bound,trace,access,ret,encoded,cursor,stack,
    resume,ptr',pushed.trans kept,body,result⟩

end Discv5.PacketEncode.X86_64
