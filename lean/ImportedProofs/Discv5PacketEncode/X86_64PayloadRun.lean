import ImportedProofs.Discv5PacketEncode.Payload
import ImportedProofs.Discv5PacketEncode.X86_64Span
import Proofs.Discv5PacketEncodeX86_64Window

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

open Crypto.X86_64 (byteView)

def copyCode (p : Children) : Region := ⟨p.copy,Copy.Image.x86_64.length⟩

structure CopyRights (base : Address) (p : Children) (g : Grants) (s : Cpu)
    (input output : Region) (returnPC : Address) : Prop where
  code : Region.Valid ⟨base,extent⟩
  direction : s.flags.df = false
  target : canonical p.copy = true
  image : Copy.X86_64.ImageLoaded p.copy s.mem
  fit : (copyCode p).Valid
  child : (copyCode p).Disjoint output
  separate : Region.Disjoint ⟨base,extent⟩ output
  slot : Region.Valid ⟨s.regs.rsp-8#64,8⟩
  align : (s.regs.rsp-8#64).toNat % 16 = 8
  childSafe : ∀ a, (copyCode p).Contains a → offLink s a
  codeSafe : ∀ a, Region.Contains ⟨base,extent⟩ a → offLink s a
  inputSafe : ∀ a, input.Contains a → offLink s a
  outputSafe : Region.Disjoint ⟨s.regs.rsp-8#64,8⟩ output
  outside : ¬(copyCode p).Contains returnPC
  canonicalReturn : canonical returnPC = true
  returnExec : g.executable returnPC
  exec : ∀ a, (copyCode p).Contains a → g.executable a
  read : ∀ a, input.Contains a → g.readable a
  readStack : ∀ a, Region.Contains ⟨s.regs.rsp-8#64,8⟩ a → g.readable a
  write : ∀ a, output.Contains a → g.writable a

theorem payload_run {g : Grants} (proof : Equal Copy.X86_64.requirements)
    (rel : Relocations base p calls) (start : Cursor base calls k.site s)
    (target : k.target p = p.copy) (rights : CopyRights base p g s input output (sitePC base k.resume))
    (d : s.regs.rdi = dst) (r : s.regs.rsi = src) (n : s.regs.rdx = len)
    (data : Payload (byteView s.mem) input output dst src len bytes) :
    let u := copyStart base p k s
    Path base s [(s,⟨.call (.rel (k.disp base p)),5⟩)] u ∧
    ∃ t trace, CopyEffect g u t trace ∧ Cursor base calls k.resume t ∧
      t.regs.rax = dst + len ∧ t.regs.rsp = s.regs.rsp ∧ Bytes (byteView t.mem) dst bytes := by
  let u := copyStart base p k s
  have link : Copy.X86_64.continuation u = sitePC base k.resume :=
    read_write_word s.mem (s.regs.rsp-8#64) (sitePC base k.resume)
  have image : Copy.X86_64.ImageLoaded p.copy u.mem := by
    unfold Copy.X86_64.ImageLoaded
    rw [← rights.image]
    unfold Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (writeN_outside s.mem _ _ (sitePC base k.resume) 8
      (rights.childSafe _ (offset_in rights.fit (List.mem_range.mp hj))))
  have entry : Copy.X86_64.Entry g u :=
    copy_entry (s := u) data.window start.live rights.direction d r n rights.align image rights.fit
      rights.child rights.slot (data.window.separate rights.outputSafe)
      (by rw [link]; exact rights.outside) (by rw [link];exact rights.canonicalReturn)
      (by rw [link];exact rights.returnExec) rights.exec rights.read rights.readStack rights.write
  have sep : Region.Disjoint ⟨base,extent⟩ ⟨s.regs.rdi,s.regs.rdx.toNat⟩ := by
    rw [d,n]
    exact data.window.separate rights.separate
  have safe : ∀ j < s.regs.rdx.toNat, offLink s (s.regs.rsi + BitVec.ofNat 64 j) := by
    rw [r,n]
    exact fun _ h => rights.inputSafe _ (data.window.read _ (offset_in data.window.source h))
  obtain ⟨jump,t,tr,post,c,ret,sp,copied⟩ :=
    copy_resume proof rel start target rights.code rights.target entry sep rights.codeSafe safe
  rw [d,n] at ret
  rw [d,r,n] at copied
  exact ⟨jump,t,tr,post,c,ret,sp,data.written copied⟩

end Discv5.PacketEncode.X86_64
