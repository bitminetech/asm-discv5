import ImportedProofs.Discv5PacketEncode.ARM64ReachMask
import ImportedProofs.Discv5PacketEncode.ARM64WireBlock
import ImportedProofs.Discv5PacketEncode.ARM64WireRun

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

variable {t : State} {j k : Site}

theorem AtBody.advance (start : AtBody base p calls l f i a text k s)
    (pc : Cursor base calls j t)
    (keep : Ambient s t) (frame : BodyFrame l f text s.mem t.mem)
    (regs : Preserved s t) (sp : t.sp = s.sp) :
    AtBody base p calls l f i a text j t :=
  ⟨start.host.transport keep frame,pc,start.regs.transport regs,sp.trans start.stack⟩

theorem wire_prefix (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 117 s)
    (masked : Masked s.mem l f i a) :
    ∃ trace t, SupplyBlock base p calls l f i a .iv s trace t ∧
      AtBody base p calls l f i a text 124 t ∧ t.readReg64 .x0 = l.packet.base + 40#64 ∧
      Ambient s t ∧ BodyFrame l f text s.mem t.mem ∧
      WithIV t.mem l f i a := by
  let q := wireListState s
  obtain ⟨path,atIv,keep,regs,sp,_⟩ :=
    wire_block w rel start.pc start.host.site sizes start.regs.out start.stack
  obtain ⟨frame,wire⟩ :=
    publish_mask s w sizes start.regs.out start.regs.total masked
  have middle : AtBody base p calls l f i a text (fieldSite .wireIV) q :=
    start.advance atIv keep frame regs sp
  have host := middle.host
  have rights := copy_rights w host.copy middle.stack host.site.rights (.field w .wireIV)
  obtain ⟨invoke,t,tr,run,ret,endPtr,stack,saved,body,after⟩ :=
    wire_iv proof rel middle.pc middle.regs.head middle.regs.out w sizes
      wire rights
  have ambient := (field_entry_ambient (p := p) (base := base) q .wireIV).trans
    (copy_ambient proof run)
  have ptr : t.readReg64 .x0 = l.packet.base + 40#64 := by
    change t.readReg64 .x0 = l.packet.base + 24#64 + 16#64 at endPtr
    rw [BitVec.add_assoc] at endPtr
    exact endPtr
  obtain ⟨_,_,dest,src,len,_,savedSp⟩ :=
    field_path .wireIV rel middle.pc middle.regs.head middle.regs.out trivial
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append invoke) run,rfl,
      copy_key base p (k := fieldTransfer .wireIV) dest src len
        (savedSp.trans middle.stack) _ tr⟩,
    middle.advance ret ambient body saved stack,ptr,
    keep.trans ambient,frame.join body,after⟩

end Discv5.PacketEncode.ARM64
