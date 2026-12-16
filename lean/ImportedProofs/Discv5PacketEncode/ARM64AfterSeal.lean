import ImportedProofs.Discv5PacketEncode.ARM64SealChoice

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem after_seal (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 142 s)
    (ptr : TailPointer s l f i a)
    (packet : PacketPrefix s.mem l i a)
    (sealed : EncodedByteList s.mem f.ciphertext.base (cipherList i a))
    (grant : s.mem.canRead (s.sp + 1056#64) 8 = true) :
    ∃ trace t, SupplyBlock base p calls l f i a .sealedBody s trace t ∧
      AtBody base p calls l f i a text 147 t ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      Outputs t.mem l i a := by
  let q := sealedArgs s (Segment.sealedBody.count i a)
  obtain ⟨path,atCall,args,_⟩ :=
    sealed_args rel start.pc arch start.stack ptr sealed grant
  have platform : Ambient s q := ⟨rfl,rfl,.refl _⟩
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.sp = f.workingSP := start.stack
  have qhost : HeaderHost base p l f text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .sealedBody
  obtain ⟨jump,t,tr,effect,resume,_,ret,kept,frame,ready⟩ :=
    wire_body proof rel atCall w sizes args packet sealed rights
  have entered : Ambient s (copyStart base p (segmentTransfer .sealedBody) q) :=
    ⟨rfl,rfl,.refl _⟩
  have ambient := entered.trans (copy_ambient proof effect)
  have stackEnd : t.sp = s.sp := ret
  have same : BodyFrame l f text s.mem t.mem := frame
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key base p (k := segmentTransfer .sealedBody) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance resume ambient same (hold.trans kept) stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.ARM64
