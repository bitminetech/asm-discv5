import Models.Discv5PacketEncodeWindow
import Proofs.Discv5PacketEncodeRISCV64Resume

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary input output link)

theorem window_ram {p : Copy.RISCV64.Placement} {s : Machine} {base : Address}
    {fromArea toArea : Region} {dst src len : Address}
    (window : CopyWindow fromArea toArea dst src len)
    (ram : LinuxBoundary p s (codeRegion base) fromArea toArea) :
    LinuxBoundary p s (codeRegion base) ⟨src,len.toNat⟩ ⟨dst,len.toNat⟩ := by
  exact ⟨ram.user, ram.profile, ram.fetchRAM,
    fun t k f a h => ram.inputRAM t k f a (window.read a h),
    fun t k f a h => ram.addressUnmasked t k f a (window.read a h), ram.dataProfile,
    fun a h => ram.readGrant a (window.read a h),
    fun t k f a h => ram.storeRAM t k f a (window.write a h), ram.execGrant,
    fun a h => ram.writeGrant a (window.write a h), ram.codeOrdinary,
    fun a h => ram.inputOrdinary a (window.read a h), fun a h => ram.outputOrdinary a (window.write a h),
    fun a b x y => ram.disjoint a b x (window.write b y),
    fun a b x y => ram.buffersDisjoint a b (window.read a x) (window.write b y),
    fun a b x y => ram.distinct a b (window.write a x) (window.write b y)⟩

theorem copy_entry {p : Copy.RISCV64.Placement} {s : Machine} {base ret : Address}
    {fromArea toArea : Region} {dst src len : Address}
    (window : CopyWindow fromArea toArea dst src len)
    (pc : s.regs.get? .PC = some base) (d : s.regs.get? .x10 = some dst)
    (r : s.regs.get? .x11 = some src) (n : s.regs.get? .x12 = some len)
    (sp : ∃ a, s.regs.get? .x2 = some a ∧ a.toNat % 16 = 0)
    (ra : s.regs.get? .x1 = some ret)
    (image : CodeLoaded p base s) (fit : (codeRegion base).Valid)
    (text : (codeRegion base).Disjoint toArea) (aligned : base.toNat % 4 = 0)
    (outside : ¬(codeRegion base).Contains ret) (returnAligned : Sail.BitVec.access ret 0 = 0#1)
    (returnExec : p.executable ret)
    (ram : LinuxBoundary p s (codeRegion base) fromArea toArea) : Copy.RISCV64.Entry p base s := by
  have dstReg : pointer s = dst := by rw [pointer,d]; rfl
  have srcReg : sourcePointer s = src := by rw [sourcePointer,r]; rfl
  have size : count s = len := by rw [count,n]; rfl
  have dest : output s = ⟨dst,len.toNat⟩ := by rw [output,size,dstReg]
  have fromSrc : input s = ⟨src,len.toNat⟩ := by rw [input,size,srcReg]
  have lr : link s = ret := by simp [link,ra]
  refine ⟨image,pc,?_,?_,?_,?_,fit,?_,?_,?_,?_,aligned,sp,?_,?_,?_,?_⟩
  · rwa [dstReg]
  · rwa [srcReg]
  · rwa [size]
  · rwa [lr]
  · rw [fromSrc]; exact window.source
  · rw [fromSrc,dest]; exact window.apart
  · rw [dest]; exact window.destination
  · rw [dest]; exact window.separate text
  · rwa [lr]
  · rwa [lr]
  · rwa [lr]
  · rw [fromSrc,dest]; exact window_ram window ram

end Discv5.PacketEncode.RISCV64
