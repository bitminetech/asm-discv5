import ImportedProofs.Discv5PacketEncode.Payload
import ImportedProofs.Discv5PacketEncode.ARM64Span
import Proofs.Discv5PacketEncodeARM64Window

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

structure CopyRights (base : Address) (p : Children) (s : State) (input output : Region) : Prop where
  code : Region.Valid ⟨base,624⟩
  stack : s.sp.toNat % 16 = 0
  image : Copy.ARM64.ImageLoaded p.copy s.mem
  fit : Region.Valid ⟨p.copy,48⟩
  separate : Region.Disjoint ⟨base,624⟩ output
  child : Region.Disjoint ⟨p.copy,48⟩ output
  text : Region.Disjoint ⟨p.copy,48⟩ ⟨base,624⟩
  read : ∀ a, input.Contains a → s.mem.canRead a 1 = true
  write : ∀ a, output.Contains a → s.mem.canWrite a 1 = true

theorem payload_run (proof : Equal Copy.ARM64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls k.site s)
    (target : k.target p = p.copy) (rights : CopyRights base p s input output)
    (d : s.readReg64 .x0 = dst) (r : s.readReg64 .x1 = src) (n : s.readReg64 .x2 = len)
    (data : Payload s.mem input output dst src len bytes) :
    let u := copyStart base p k s
    Path base calls s [(s,.bl (k.disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls k.resume t ∧
      t.readReg64 .x0 = dst + len ∧ t.sp = s.sp ∧ Bytes t.mem dst bytes := by
  let u := copyStart base p k s
  obtain ⟨align,exec,_⟩ := start.image k.resume
  have inside : Region.Contains ⟨base,624⟩ (sitePC base k.resume) :=
    offset_in rights.code (i := 4*k.resume.val) (by change 4*k.resume.val < 624; have := k.resume.isLt; omega)
  have outside : ¬Region.Contains ⟨p.copy,48⟩ (sitePC base k.resume) :=
    fun h => rights.text _ h inside
  have entry : Copy.ARM64.Entry u :=
    copy_entry (s := u) data.window start.live d r n rights.stack rights.image rights.fit rights.child
      outside align exec rights.read rights.write
  have sep : Region.Disjoint ⟨base,624⟩ ⟨s.readReg64 .x0,(s.readReg64 .x2).toNat⟩ := by
    rw [d,n]
    exact data.window.separate rights.separate
  obtain ⟨jump,t,tr,post,c,ret,sp,copied⟩ := copy_resume proof rel start target rights.code entry sep
  rw [d,n] at ret
  rw [d,r,n] at copied
  exact ⟨jump,t,tr,post,c,ret,sp,data.written copied⟩

end Discv5.PacketEncode.ARM64
