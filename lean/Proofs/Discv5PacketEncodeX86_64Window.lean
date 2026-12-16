import Models.Discv5PacketEncodeWindow
import Proofs.Discv5PacketEncodeX86_64Resume

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

open Discv5.Copy.X86_64 (code source destination continuation)

theorem copy_entry {s : Cpu} {g : Grants} {input output : Region} {dst src len : Address}
    (window : CopyWindow input output dst src len)
    (live : s.ms = none) (clear : s.flags.df = false)
    (d : s.regs.rdi = dst) (r : s.regs.rsi = src) (n : s.regs.rdx = len)
    (sp : s.regs.rsp.toNat % 16 = 8)
    (image : Copy.X86_64.ImageLoaded s.rip s.mem) (fit : (code s).Valid)
    (text : (code s).Disjoint output)
    (slot : (Copy.X86_64.stack s).Valid) (link : (Copy.X86_64.stack s).Disjoint ⟨dst,len.toNat⟩)
    (outside : ¬(code s).Contains (continuation s))
    (canonicalReturn : canonical (continuation s) = true)
    (returnExec : g.executable (continuation s))
    (exec : ∀ a, (code s).Contains a → g.executable a)
    (read : ∀ a, input.Contains a → g.readable a)
    (readStack : ∀ a, (Copy.X86_64.stack s).Contains a → g.readable a)
    (write : ∀ a, output.Contains a → g.writable a) : Copy.X86_64.Entry g s := by
  have dest : destination s = ⟨dst,len.toNat⟩ := by rw [destination,d,n]
  have fromSrc : source s = ⟨src,len.toNat⟩ := by rw [source,r,n]
  refine ⟨image,live,clear,fit,?_,?_,slot,?_,?_,?_,sp,canonicalReturn,outside,
    returnExec,exec,?_,readStack,?_⟩
  · rw [fromSrc]; exact window.source
  · rw [dest]; exact window.destination
  · rw [fromSrc,dest]; exact window.apart
  · rw [dest]; exact window.separate text
  · rwa [dest]
  · rw [fromSrc]; exact fun a h => read a (window.read a h)
  · rw [dest]; exact fun a h => write a (window.write a h)

end Discv5.PacketEncode.X86_64
