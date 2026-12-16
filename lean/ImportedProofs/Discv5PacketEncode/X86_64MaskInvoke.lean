import ImportedProofs.Discv5PacketEncode.X86_64MaskLoader
import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep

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

theorem mask_invoke {s : Cpu} {targets : Children} {calls : CallWords} {auth : Crypto.Baseline.Authority}
    (w : Workspace l f i text) (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (fit : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid)
    (mapped : ∀ q, (⟨base,extent⟩ : Discv5.Baseline.Region).Contains q → text q)
    (rel : Relocations base targets calls)
    (start : Cursor base calls 110 s) (allowed : canonical targets.ctr = true)
    (regs : BodyRegisters s l i) (sp : s.regs.rsp = f.workingSP)
    (canonicalRet : canonical (sitePC base Transfer.ctr.resume) = true)
    (prior : MaskReady (byteView s.mem) l f i a) :
    let t := ctrArgs s
    let child := dispatchTo t (targets.ctr) (sitePC base Transfer.ctr.resume)
    ∀ (_rights : DataRights l f (Readable auth) (Writable auth))
    (_loadedImage : ∀ p, maskImage targets.ctr p → text p)
    (_images : MaskLoader targets.ctr auth child)
    (peer : Peer (packetScope l f text)) (tick : Nat),
    Path base s (ctrTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.ctr.disp base targets)),5⟩)] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
    ∃ (out : Cpu) (events : List wrapperSpecification.Event),
      CtrScheduledRun targets.ctr auth peer tick child events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace targets.ctr (sitePC base Transfer.ctr.resume) l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f text) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f text).protected f.ctr f.masked child out ∧
      EncodedByteList (byteView out.mem) f.masked.base (maskList i a) ∧
      Cursor base calls Transfer.ctr.resume out ∧ out.regs.rsp = f.workingSP ∧
      Preserved s out ∧ BodyFrame l f text (byteView s.mem) (byteView out.mem) ∧
      Masked (byteView out.mem) l f i a := by
  let t := ctrArgs s
  let child := dispatchTo t (targets.ctr) (sitePC base Transfer.ctr.resume)
  intro _ _ rights loadedImage images peer tick
  obtain ⟨path,jump,site,atPC,live,mem⟩ :=
    ctr_jump (l := l) (f := f) arch rel start allowed regs.dest regs.head sp
  have pushed : Preserved s child := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have host := mask_loaded images site atPC live canonicalRet
  obtain ⟨out,events,run,bound,trace,access,ret,encoded,cursor,stack,kept,body,result⟩ :=
    mask_at_call w arch sizes fit mapped start.image mem sp site prior rights loadedImage host peer tick
  exact ⟨path,jump,site,out,events,run,bound,trace,access,ret,encoded,cursor,stack,
    pushed.trans kept,body,result⟩

end Discv5.PacketEncode.X86_64
