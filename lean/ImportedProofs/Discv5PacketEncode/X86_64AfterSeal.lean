import ImportedProofs.Discv5PacketEncode.X86_64SealChoice

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem after_seal (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls g l f i a text 140 s)
    (ptr : TailPointer s l f i a)
    (packet : PacketPrefix (byteView s.mem) l i a)
    (sealed : EncodedByteList (byteView s.mem) f.ciphertext.base (cipherList i a)) :
    ∃ trace t, SupplyBlock base p calls g l f i a .sealedBody s trace t ∧
      AtBody base p calls g l f i a text 144 t ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      Outputs (byteView t.mem) l i a := by
  let q := sealedState s
  obtain ⟨path,atCall,args,_⟩ :=
    sealed_args rel start.pc arch start.stack ptr sealed
  have platform : Ambient s q := rfl
  have hold : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : q.regs.rsp = f.workingSP := start.stack
  have qhost : HeaderHost base p g l f text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost arch stack .sealedBody
  obtain ⟨jump,t,tr,effect,resume,_,ret,kept,frame,ready⟩ :=
    wire_body proof rel atCall w sizes arch stack args packet sealed rights
  have entered : Ambient s (copyStart base p (segmentTransfer .sealedBody) q) :=
    rfl
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd : t.regs.rsp = s.regs.rsp := ret
  have same : BodyFrame l f text (byteView s.mem) (byteView t.mem) := frame
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key base p (k := segmentTransfer .sealedBody) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance arch resume ambient same (hold.trans kept) stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.X86_64
