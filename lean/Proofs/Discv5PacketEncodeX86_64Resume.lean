import Proofs.Discv5PacketEncodeX86_64Transfer
import Proofs.Discv5PacketEncodeX86_64Copy

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

theorem caller_preserved {m n : Mem} (image : ImageLoaded base calls m)
    (fit : Region.Valid ⟨base,extent⟩)
    (code : ∀ a, Region.Contains ⟨base,extent⟩ a → n.read a = m.read a) :
    ImageLoaded base calls n := by
  unfold ImageLoaded at *
  rw [← image]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  rw [code _ (offset_in fit (List.mem_range.mp hi))]

def copyStart (base : Address) (p : Children) (k : Transfer) (s : Cpu) :=
  dispatchTo s p.copy (sitePC base k.resume)

def offLink (s : Cpu) (a : Address) : Prop :=
  ∀ j < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j

theorem copy_resume (proof : Equal Copy.X86_64.requirements) {g : Grants} {k : Transfer}
    (rel : Relocations base p calls) (start : Cursor base calls k.site s)
    (target : k.target p = p.copy) (fit : Region.Valid ⟨base,extent⟩)
    (canonicalTarget : canonical p.copy = true)
    (entry : Copy.X86_64.Entry g (copyStart base p k s))
    (separate : Region.Disjoint ⟨base,extent⟩ ⟨s.regs.rdi,s.regs.rdx.toNat⟩)
    (codeSafe : ∀ a, Region.Contains ⟨base,extent⟩ a → offLink s a)
    (sourceSafe : ∀ i < s.regs.rdx.toNat, offLink s (s.regs.rsi + BitVec.ofNat 64 i)) :
    let u := copyStart base p k s
    Path base s [(s,⟨.call (.rel (k.disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls k.resume t ∧
      t.regs.rax = s.regs.rdi + s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
      (∀ j < s.regs.rdx.toNat, t.mem.read (s.regs.rdi + BitVec.ofNat 64 j) =
        s.mem.read (s.regs.rsi + BitVec.ofNat 64 j)) := by
  have jump := transfer_path k rel start (by rw [target,canonicalTarget])
  rw [target] at jump
  let u := copyStart base p k s
  obtain ⟨t,tr,post⟩ := copy_effect proof entry
  have same (a) (away : offLink s a) : u.mem.read a = s.mem.read a :=
    writeN_outside s.mem _ _ (sitePC base k.resume) 8 away
  have code (a) (inside : Region.Contains ⟨base,extent⟩ a) : t.mem.read a = s.mem.read a :=
    (post.frame a (separate a inside)).trans (same a (codeSafe a inside))
  have ptr : t.regs.rsp = s.regs.rsp - 8#64 + 8#64 := post.sp
  rw [BitVec.sub_add_cancel] at ptr
  have link : Copy.X86_64.continuation u = sitePC base k.resume :=
    read_write_word s.mem (s.regs.rsp-8#64) (sitePC base k.resume)
  exact ⟨jump,t,tr,post,⟨post.live,post.run.2.trans link,caller_preserved start.image fit code⟩,
    post.cursor,ptr,fun j hj => (post.bytes j hj).trans (same _ (sourceSafe j hj))⟩

end Discv5.PacketEncode.X86_64
