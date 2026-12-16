import ImportedProofs.Discv5PacketEncode.RISCV64ReachMask
import ImportedProofs.Discv5PacketEncode.RISCV64WireBlock
import ImportedProofs.Discv5PacketEncode.RISCV64WireRun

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

variable {t : Machine} {j k : SiteIndex}

theorem AtBody.advance (start : AtBody linked p base stop l f i a text k s)
    (pc : t.regs.get? .PC = some (sitePC linked base j))
    (keep : Ambient p s t) (frame : BodyFrame l f text (ramView p s) (ramView p t))
    (regs : Preserved s t) (sp : t.regs.get? .x2 = s.regs.get? .x2) :
    AtBody linked p base stop l f i a text j t :=
  ⟨start.host.transport keep frame,pc,start.regs.transport regs,sp.trans start.stack⟩

theorem wire_prefix (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (start : AtBody linked p base stop l f i a text 126 s)
    (masked : Masked (ramView p s) l f i a) :
    ∃ trace t, SupplyBlock linked p base stop l f i a .iv s trace t ∧
      AtBody linked p base stop l f i a text 133 t ∧ t.regs.get? .x10 = some (l.packet.base + 40#64) ∧
      Ambient p s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      WithIV (ramView p t) l f i a := by
  let q := wireListState linked p s base l.packet.base (BitVec.ofNat 64 (resultBytes i a).size)
  obtain ⟨path,atIv,keep,regs,sp,_⟩ :=
    wire_block w start.pc start.host.words sizes start.regs
  obtain ⟨frame,wire⟩ :=
    publish_mask linked p base s w sizes start.host.words.host.current.site.unique
      (start.host.words.wire_mapping w sizes) masked
  have middle : AtBody linked p base stop l f i a text (fieldSite .wireIV) q :=
    start.advance atIv keep frame regs sp
  have host := middle.host.words.host.current
  have filled : Filling q (setupField l base q .wireIV) :=
    .count (.src (.dst .start _ _) _ _) _ _
  have rights := copy_rights w (host.fields .wireIV) host.site.unique
    (filled.stack.trans middle.stack) host.data (.field w .wireIV)
  obtain ⟨invoke,t,tr,run,ret,_,endPtr,stack,saved,body,after⟩ :=
    wire_iv proof host.fill middle.pc middle.regs.head middle.regs.out w sizes
      host.site.unique wire rights
  have ambient := (field_entry_ambient (p := p) (linked := linked) (base := base) q .wireIV l).trans
    (copy_ambient run)
  have ptr : t.regs.get? .x10 = some (l.packet.base + 40#64) := by
    change t.regs.get? .x10 = some (l.packet.base + 24#64 + 16#64) at endPtr
    rw [BitVec.add_assoc] at endPtr
    exact endPtr
  obtain ⟨_,_,dest,src,len,fill⟩ :=
    field_path .wireIV host.fill middle.pc middle.regs.head middle.regs.out trivial
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append invoke) run,rfl,
      copy_key linked base (k := fieldTransfer .wireIV) dest src len
        (fill.stack.trans middle.stack) _ tr⟩,
    middle.advance ret ambient body saved stack,ptr,
    keep.trans ambient,frame.join body,after⟩

end Discv5.PacketEncode.RISCV64
