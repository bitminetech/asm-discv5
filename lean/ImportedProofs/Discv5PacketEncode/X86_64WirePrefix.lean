import ImportedProofs.Discv5PacketEncode.X86_64ReachMask
import ImportedProofs.Discv5PacketEncode.X86_64WireBlock
import ImportedProofs.Discv5PacketEncode.X86_64WireRun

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

variable {t : Cpu} {j k : Site}

theorem AtBody.advance (start : AtBody base p calls g l f i a text k s)
    (arch : f.isa = .x86_64)
    (pc : Cursor base calls j t)
    (keep : Ambient s t) (frame : BodyFrame l f text (byteView s.mem) (byteView t.mem))
    (regs : Preserved s t) (sp : t.regs.rsp = s.regs.rsp) :
    AtBody base p calls g l f i a text j t :=
  ⟨start.host.transport keep frame,pc,start.regs.transport regs,sp.trans start.stack,
   start.lengths.transport frame arch start.stack (sp.trans start.stack)⟩

theorem wire_prefix (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64)
    (start : AtBody base p calls g l f i a text 115 s)
    (masked : Masked (byteView s.mem) l f i a) :
    ∃ trace t, SupplyBlock base p calls g l f i a .iv s trace t ∧
      AtBody base p calls g l f i a text 122 t ∧ t.regs.rax = l.packet.base + 40#64 ∧
      Ambient s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      WithIV (byteView t.mem) l f i a := by
  let q := wireListState base s
  obtain ⟨path,atIv,keep,regs,sp⟩ :=
    wire_block w rel start.pc start.host.site sizes start.regs.out
  obtain ⟨frame,wire⟩ :=
    publish_mask base s w sizes arch start.stack start.regs.out start.lengths.2 masked
  have middle : AtBody base p calls g l f i a text (fieldSite .wireIV) q :=
    start.advance arch atIv keep frame regs sp
  have host := middle.host
  have inside : Region.Contains ⟨base,extent⟩ (sitePC base (fieldTransfer .wireIV).resume) := by
    apply offset_in host.copy.code
    change offsets[(fieldTransfer .wireIV).resume.val]! < extent
    decide
  have rights := copy_rights w host.copy arch middle.stack inside host.site.rights (.field w .wireIV)
  obtain ⟨invoke,t,tr,run,ret,endPtr,stack,saved,body,after⟩ :=
    wire_iv proof rel middle.pc middle.regs.head middle.regs.out w sizes
      arch middle.stack wire rights
  have ambient := (field_entry_ambient (p := p) (base := base) q .wireIV).trans
    (copy_ambient run)
  have ptr : t.regs.rax = l.packet.base + 40#64 := by
    change t.regs.rax = l.packet.base + 24#64 + 16#64 at endPtr
    rw [BitVec.add_assoc] at endPtr
    exact endPtr
  obtain ⟨_,_,dest,src,len,_,savedSp⟩ :=
    field_path .wireIV rel middle.pc middle.regs.head middle.regs.out trivial
  exact ⟨_,t,⟨start.pc,start.regs,start.stack,.copy (path.append invoke) run,rfl,
      copy_key base p (k := fieldTransfer .wireIV) dest src len
        (savedSp.trans middle.stack) _ tr⟩,
    middle.advance arch ret ambient body saved stack,ptr,
    keep.trans ambient,frame.join body,after⟩

end Discv5.PacketEncode.X86_64
