import ImportedProofs.Discv5PacketEncode.RISCV64Supply
import ImportedProofs.Discv5PacketEncode.RISCV64BodyHost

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

theorem plain_pass (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (host : BodyHost linked p base stop l f i text s)
    (start : s.regs.get? .PC = some (sitePC linked base 117))
    (regs : BodyRegisters s l i a) (sp : s.regs.get? .x2 = some f.workingSP)
    (length : s.regs.get? .x5 = some (BitVec.ofNat 64 (clear i a).size - 16#64))
    (slots : PlainSlots (ramView p s) l f i a) :
    let q := toMaskArgs s base f.workingSP l.head ((BitVec.ofNat 64 (clear i a).size) - 16#64)
    let u := copyStart linked base (segmentTransfer .plain) q
    ∃ t trace, BodyReplay linked base stop s
      ((toMaskTrace linked s base f.workingSP l.head) ++ [(q,siteAt linked (segmentTransfer Segment.plain).site)]) u ∧ CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      SegmentArgs l f i a .plain q ∧ q.regs.get? .x2 = some f.workingSP ∧
      t.regs.get? .PC = some (sitePC linked base 121) ∧ BodyHost linked p base stop l f i text t ∧
      BodyRegisters t l i a ∧ t.regs.get? .x2 = some f.workingSP ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      MaskReady (ramView p t) l f i a := by
  let q := toMaskArgs s base f.workingSP l.head ((BitVec.ofNat 64 (clear i a).size) - 16#64)
  let u := copyStart linked base (segmentTransfer .plain) q
  obtain ⟨path,atCall,args,_⟩ :=
    plain_args host.preparing start arch sp regs.head sizes length
  have prep : Preparing s q := .arg12 (.arg11 (.arg10 .start _ _) _ _) _ _
  have platform := prep.ambient p
  have hold := prep.preserved
  have stack := (prep.keeps .x2 (by decide)).trans sp
  have qhost : BodyHost linked p base stop l f i text q :=
    host.transport platform (BodyFrame.refl w _)
  have rights := segment_rights w qhost stack .plain
  obtain ⟨jump,t,tr,effect,resume,_,_,ret,kept,frame,ready⟩ :=
    copy_plain proof qhost.words.ready atCall w sizes qhost.words.host.current.site.unique args slots rights
  have entered : Ambient p s u := platform.dispatch _ _
  have ambient := entered.trans (copy_ambient effect)
  have stackEnd := ret.trans stack
  have same : BodyFrame l f text (ramView p s) (ramView p t) := frame
  exact ⟨t,tr,path.append jump,effect,args,stack,resume,host.transport ambient same,
    regs.transport (hold.trans kept),stackEnd,
    ambient,same,ready⟩

end Discv5.PacketEncode.RISCV64
