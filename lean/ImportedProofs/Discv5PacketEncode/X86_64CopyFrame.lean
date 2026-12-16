import ImportedProofs.Discv5PacketEncode.WriteFrame
import ImportedProofs.Discv5PacketEncode.X86_64PayloadRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}
    {dst len : Address} {k : Transfer}

open Crypto.X86_64 (byteView)

theorem away_link (v : f.Valid) (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP)
    (q : Address) (away : ¬f.childLink.Contains q) : offLink s q := by
  intro j hj eq
  have size : f.childLink.bytes = 8 := by simp [Frame.childLink,Frame.slot,Frame.linkSize,arch]
  have baseEq : f.childLink.base = s.regs.rsp - 8#64 := by
    rw [v.callee_slots.2.2,sp]
    simp [Frame.childSP,Frame.linkSize,arch]
  rw [eq,← baseEq] at away
  exact away (Crypto.ARM64.Imported.caller_region_contains_offset f.childLink
    (v.area_address 1).2.1 j (size.symm ▸ hj))

theorem copy_frame {t : Cpu} {g : Grants} {trace}
    (effect : CopyEffect g (copyStart base p k s) t trace)
    (dest : s.regs.rdi = dst) (length : s.regs.rdx = len)
    (fit : Region.Valid ⟨dst,len.toNat⟩)
    (v : f.Valid) (arch : f.isa = .x86_64) (sp : s.regs.rsp = f.workingSP) :
    WriteFrame l f text (byteView s.mem) (byteView t.mem) ⟨dst,len.toNat⟩ := by
  refine ⟨fit,?_⟩
  intro q _ link outside
  have same : (copyStart base p k s).mem.read q = s.mem.read q :=
    writeN_outside s.mem _ _ (sitePC base k.resume) 8 (away_link v arch sp q link)
  have off : ¬(Copy.X86_64.destination (copyStart base p k s)).Contains q := by
    change ¬Region.Contains ⟨s.regs.rdi,s.regs.rdx.toNat⟩ q
    rw [dest,length]
    exact outside
  exact (effect.frame q off).trans same

end Discv5.PacketEncode.X86_64
