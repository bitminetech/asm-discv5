import ImportedProofs.Discv5PacketEncode.CopyRegions
import ImportedProofs.Discv5PacketEncode.X86_64CopyFrame

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

structure CopyHost (base : Address) (p : Children) (g : Grants) (s : Cpu)
    (text : Address → Prop) : Prop where
  code : Region.Valid ⟨base,extent⟩
  parent : ∀ a, Region.Contains ⟨base,extent⟩ a → text a
  direction : s.flags.df = false
  target : canonical p.copy = true
  image : Copy.X86_64.ImageLoaded p.copy s.mem
  fit : (copyCode p).Valid
  child : ∀ a, (copyCode p).Contains a → text a
  separate : (copyCode p).Disjoint ⟨base,extent⟩
  read : ∀ a, text a → g.readable a
  exec : ∀ a, (copyCode p).Contains a → g.executable a
  continuation : ∀ a, Region.Contains ⟨base,extent⟩ a → canonical a = true ∧ g.executable a

theorem copy_rights {g : Grants} {ret : Address} (w : Workspace l f i text)
    (host : CopyHost base p g s text) (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP) (inside : Region.Contains ⟨base,extent⟩ ret)
    (data : DataRights l f g.readable g.writable)
    (zones : CopyRegions l f text input output) : CopyRights base p g s input output ret := by
  have eq : s.regs.rsp - 8#64 = f.childSP := by
    rw [sp]; simp [Frame.childSP,Frame.linkSize,arch]
  have slot : (⟨s.regs.rsp-8#64,8⟩ : Region) = nativeRegion f.childLink := by
    unfold nativeRegion
    rw [eq,w.stack.callee_slots.2.2]
    simp [Frame.childLink,Frame.slot,Frame.linkSize,arch]
  have safe (q) (h : text q) : offLink s q :=
    away_link w.stack arch sp q
      (fun hit => w.separate q (.inl ((w.stack.area_address 1).2.2 _ hit)) (.inl h))
  obtain ⟨target,exec⟩ := host.continuation _ inside
  refine ⟨host.code,host.direction,host.target,host.image,host.fit,
    zones.write.outside w host.child,zones.write.outside w host.parent,?_,?_,
    fun q h => safe _ (host.child q h),fun q h => safe _ (host.parent q h),
    fun q h => away_link w.stack arch sp q (zones.read q h).2,?_,
    fun hit => host.separate _ hit inside,target,exec,host.exec,
    fun q h => data.protected host.read q (zones.read q h).1,?_,
    fun q h => data.writable q (zones.write q h).1⟩
  · rw [slot]; exact (w.stack.area_address 1).2.1
  · rw [eq,w.stack.call_alignment.2.2.2.1]
    simp [Frame.linkSize,arch]
  · rw [slot]
    exact fun q h hit => (zones.write q hit).2 h
  · rw [slot]
    exact fun q h => data.readable q (.inr (.inl ((w.stack.area_address 1).2.2 q h)))

end Discv5.PacketEncode.X86_64
