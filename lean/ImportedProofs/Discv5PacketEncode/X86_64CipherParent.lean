import ImportedProofs.Discv5PacketEncode.X86_64CipherReplay

namespace Discv5.PacketEncode.X86_64
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

open Crypto.Baseline (CallAccess DataRace borrow_accesses_race_free)
open Crypto.X86_64.Linked (LinkedSchedule)

section
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView savedReg)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR.X86_64

open Crypto.Poly1305.X86_64 (Readable Writable)

theorem mask_parent {s : X86.Cpu} {link : BitVec 64} {image : BitVec 64 → Prop} {auth : Authority}
    (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : MaskData (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loaded : ∀ p, maskImage base p → image p)
    (host : MaskPlatform base auth s)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    ∃ (out : Cpu) (events : List wrapperSpecification.Event),
      CtrScheduledRun base auth peer tick s events out ∧
      events.length ≤ maskBound i a ∧ MaskTrace base link l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ wrapperSpecification.accesses e,
        CallAccess (packetScope l f image) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f image).protected f.ctr f.masked s out ∧
      EncodedByteList (byteView out.mem) f.masked.base (maskList i a) := by
  obtain ⟨call,state,authority,n,k,args,here,inside⟩ :=
    mask_entry site w arch sizes data rights loaded host
  obtain ⟨out,events,ran,bound,trace,access,ret,encoded⟩ :=
    mask_certified call (childPeer peer tick inside) args sizes here n w.stack arch k
      (packetScope l f image).protected (fun j t p hp => peer.keeps (tick+j) t p hp)
  change CtrScheduledRun base call.authority (childPeer peer tick inside) 0 call.cpu events out at ran
  rw [authority,state] at ran
  rw [state] at ret
  refine ⟨out,events,ctr_schedule_parent peer inside ran,bound,trace,?_,ret,encoded⟩
  intro e he act h
  have grant := inside.access (access e he act h)
  exact ⟨grant,fun j q => borrow_accesses_race_free _ _ _ grant (peer.permitted j q)⟩

end

section
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView platformState savedReg)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan literalRegion literalsOffset literals)
open Crypto.AES128GCMAE.X86_64

theorem seal_parent {s : X86.Cpu} {link : BitVec 64} {image : BitVec 64 → Prop} {auth : Authority}
    (site : SealSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : SealData (byteView s.mem) l f i a)
    (rights : DataRights l f (Readable auth) (Writable auth))
    (loaded : ∀ p, sealImage base p → image p)
    (host : SealPlatform base auth s)
    (used : i.flag ≠ 1)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    ∃ (out : Cpu) (events : List specification.Event),
      LinkedSchedule (family base) auth peer tick s events out ∧
      events.length ≤ sealBound i a ∧ SealTrace base link l f i a events ∧
      (∀ e ∈ events, ∀ act ∈ specification.accesses e,
        CallAccess (packetScope l f image) act ∧ ∀ j q, ¬DataRace act (peer.event j q)) ∧
      CipherReturn (packetScope l f image).protected f.gcm f.ciphertext s out ∧
      EncodedByteList (byteView out.mem) f.ciphertext.base (cipherList i a) := by
  obtain ⟨call,state,authority,n,m,k,args,here,inside⟩ :=
    seal_entry site w arch sizes data rights loaded host
  obtain ⟨out,events,ran,bound,trace,access,ret,encoded⟩ :=
    seal_certified call (childPeer peer tick inside) args sizes used here w.stack arch k
      (packetScope l f image).protected (fun j t p hp => peer.keeps (tick+j) t p hp)
  change LinkedSchedule (family base) call.authority (childPeer peer tick inside) 0 call.cpu events out at ran
  rw [authority,state] at ran
  rw [state] at ret
  refine ⟨out,events,gcm_schedule_parent peer inside ran,bound,trace,?_,ret,encoded⟩
  intro e he act h
  have grant := inside.access (access e he act h)
  exact ⟨grant,fun j q => borrow_accesses_race_free _ _ _ grant (peer.permitted j q)⟩

end

end Discv5.PacketEncode.X86_64
