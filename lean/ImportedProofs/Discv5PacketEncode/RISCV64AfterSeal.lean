import ImportedProofs.Discv5PacketEncode.RISCV64SealChoice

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

theorem after_seal (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (start : AtBody linked p base stop l f i a text 151 s)
    (ptr : TailPointer s l f i a)
    (packet : PacketPrefix (ramView p s) l i a)
    (sealed : EncodedByteList (ramView p s) f.ciphertext.base (cipherList i a))
    (grant : WordRead p (put (tailSourceArgs s base (Segment.sealedBody.dst l f i a) f.workingSP)
      .nextPC (fallPC linked base 154)) (f.workingSP+1168#64)) :
    ∃ trace t, SupplyBlock linked p base stop l f i a .sealedBody s trace t ∧
      AtBody linked p base stop l f i a text 156 t ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      Outputs (ramView p t) l i a := by
  let dst := (Segment.sealedBody.dst l f i a)
  let q := sealedArgs s base dst f.workingSP (Segment.sealedBody.count i a)
  have first : Preparing s (tailSource1 s base dst) := .arg10 .start _ _
  have second : Preparing s (tailSource2 s base dst f.workingSP) := .arg11 first _ _
  have h1 := start.host.preparing _ first
  have h2 := start.host.words.transport (second.ambient p) (fun _ _ => rfl)
  obtain ⟨k3,h3,_,_⟩ := h2.data (base+484#64) .x5 (f.workingSP+1152#64) (by decide)
  obtain ⟨path,atCall,args,_⟩ :=
    sealed_args start.host.words.ready start.pc ptr start.stack h1 h2.ready h3.ready grant
      arch rfl rfl sealed
  have platform : Ambient p s q :=
    ((second.ambient p).trans k3).data _ .x12 _ (by decide)
  have hold : Preserved s q := by
    constructor <;> simp [q,sealedArgs,tailSourceArgs,tailSource2,tailSource1,advanceData,read_put_other]
  have sp : q.regs.get? .x2 = s.regs.get? .x2 := by
    simp [q,sealedArgs,tailSourceArgs,tailSource2,tailSource1,advanceData,read_put_other]
  have stack := sp.trans start.stack
  have qhost : BodyHost linked p base stop l f i text q :=
    start.host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .sealedBody
  obtain ⟨jump,t,tr,effect,resume,_,_,ret,kept,frame,ready⟩ :=
    wire_body proof qhost.words.ready atCall w sizes qhost.words.host.current.site.unique args packet sealed rights
  have entered : Ambient p s (copyStart linked base (segmentTransfer .sealedBody) q) :=
    platform.dispatch _ _
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd : t.regs.get? .x2 = s.regs.get? .x2 := ret.trans sp
  have same : BodyFrame l f text (ramView p s) (ramView p t) := frame
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append jump) effect,rfl,
      copy_key linked base (k := segmentTransfer .sealedBody) args.1 args.2.1 args.2.2 stack _ tr⟩,
    start.advance resume ambient same (hold.trans kept) stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.RISCV64
