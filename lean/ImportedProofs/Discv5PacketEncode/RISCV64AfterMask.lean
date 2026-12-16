import ImportedProofs.Discv5PacketEncode.RISCV64WirePrefix

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem wire_header (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (start : AtBody linked p base stop l f i a text 133 s)
    (dst : s.regs.get? .x10 = some (l.packet.base + 40#64)) (iv : WithIV (ramView p s) l f i a) :
    ∃ trace t, SupplyBlock linked p base stop l f i a .masked s trace t ∧
      AtBody linked p base stop l f i a text 136 t ∧ t.regs.get? .x10 = some (Segment.sealedBody.dst l f i a) ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      PacketPrefix (ramView p t) l i a := by
  let q := fromMaskArgs s base f.workingSP (BitVec.ofNat 64 (clear i a).size)
  obtain ⟨path,atCall,args,_⟩ :=
    masked_args start.host.preparing start.pc arch start.stack dst sizes start.regs.header
  have prep : Preparing s q := .arg12 (.arg11 .start _ _) _ _
  have platform := prep.ambient p
  have hold := prep.preserved
  have stack := (prep.keeps .x2 (by decide)).trans start.stack
  have qhost : BodyHost linked p base stop l f i text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .masked
  obtain ⟨jump,t,tr,effect,resume,_,endPtr,ret,kept,frame,ready⟩ :=
    wire_mask proof qhost.words.ready atCall w sizes qhost.words.host.current.site.unique args iv rights
  have entered : Ambient p s (copyStart linked base (segmentTransfer .masked) q) :=
    platform.dispatch _ _
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd : t.regs.get? .x2 = s.regs.get? .x2 := ret.trans (prep.keeps .x2 (by decide))
  have same : BodyFrame l f text (ramView p s) (ramView p t) := frame
  rw [(Segment.next l f sizes).1] at endPtr
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key linked base (k := segmentTransfer .masked) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance resume ambient same (hold.trans kept) stackEnd,
    endPtr,ambient,same,ready⟩

theorem after_mask (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (start : AtBody linked p base stop l f i a text 126 s) (masked : Masked (ramView p s) l f i a) :
    ∃ first mid second t,
      SupplyBlock linked p base stop l f i a .iv s first mid ∧ SupplyBlock linked p base stop l f i a .masked mid second t ∧
      AtBody linked p base stop l f i a text 136 t ∧ t.regs.get? .x10 = some (Segment.sealedBody.dst l f i a) ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      PacketPrefix (ramView p t) l i a := by
  obtain ⟨first,mid,run,atHeader,ptr,keep,frame,iv⟩ :=
    wire_prefix proof w sizes start masked
  obtain ⟨second,t,rest,atTail,tailPtr,stable,same,wire⟩ :=
    wire_header proof w sizes arch atHeader ptr iv
  exact ⟨first,mid,second,t,run,rest,atTail,tailPtr,keep.trans stable,frame.join same,wire⟩

end Discv5.PacketEncode.RISCV64
