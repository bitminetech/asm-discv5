import ImportedProofs.Discv5PacketEncode.Payload
import ImportedProofs.Discv5PacketEncode.RISCV64Span
import Proofs.Discv5PacketEncodeRISCV64Window

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary)

def copyPC (base : Address) := base + (-3216 : Address)

structure CopyRights (linked : LinkedImage) (p : Placement) (base : Address) (s : Machine)
    (input output : Region) (k : Transfer) : Prop where
  aligned : Sail.BitVec.access (k.target linked base) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base k.site)) =
    .ok true (put s .nextPC (fallPC linked base k.site))
  stack : ∃ a, s.regs.get? .x2 = some a ∧ a.toNat % 16 = 0
  image : CodeLoaded (copyPlacement p) (copyPC base) (copyStart linked base k s)
  fit : (codeRegion (copyPC base)).Valid
  text : (codeRegion (copyPC base)).Disjoint output
  codeAligned : (copyPC base).toNat % 4 = 0
  outside : ¬(codeRegion (copyPC base)).Contains (sitePC linked base k.resume)
  returnAligned : Sail.BitVec.access (sitePC linked base k.resume) 0 = 0#1
  returnExec : p.executable (sitePC linked base k.resume)
  ram : LinuxBoundary (copyPlacement p) (copyStart linked base k s) (codeRegion (copyPC base)) input output
  separate : ∀ a, (callerCode base).Contains a → ∀ b, output.Contains b →
    (p.physical a).toNat ≠ (p.physical b).toNat

theorem payload_run (proof : Equal Copy.RISCV64.requirements)
    (start : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base k.site))
    (target : k.offset linked = -3216) (rights : CopyRights linked p base s input output k)
    (d : s.regs.get? .x10 = some dst) (r : s.regs.get? .x11 = some src)
    (n : s.regs.get? .x12 = some len)
    (data : Payload (ramView p s) input output dst src len bytes) :
    let u := copyStart linked base k s
    BodyReplay linked base stop s [(s,siteAt linked k.site)] u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base k.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (dst + len) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Bytes (ramView p t) dst bytes := by
  let u := copyStart linked base k s
  have entry : Copy.RISCV64.Entry (copyPlacement p) (copyPC base) u := by
    refine copy_entry (ret := sitePC linked base k.resume) data.window (read_put _ _ _) ?_ ?_ ?_ ?_ ?_
      rights.image rights.fit rights.text rights.codeAligned rights.outside rights.returnAligned
      rights.returnExec rights.ram
    · simp [u,copyStart,dispatchTo,read_put_other,d]
    · simp [u,copyStart,dispatchTo,read_put_other,r]
    · simp [u,copyStart,dispatchTo,read_put_other,n]
    · obtain ⟨ptr,reg,aligned⟩ := rights.stack
      exact ⟨ptr,by simp [u,copyStart,dispatchTo,read_put_other,reg],aligned⟩
    · simp [u,copyStart,dispatchTo,read_put_other,read_put]
  have addr : pointer s = dst := by rw [pointer,d]; rfl
  have fromSrc : sourcePointer s = src := by rw [sourcePointer,r]; rfl
  have size : count s = len := by rw [count,n]; rfl
  have sep : ∀ a, (callerCode base).Contains a → ∀ j < (count s).toNat,
      (p.physical a).toNat ≠ (p.physical (pointer s + BitVec.ofNat 64 j)).toNat := by
    rw [size,addr]
    exact fun a h _ fit => rights.separate a h _ (data.window.write _ (offset_in_region data.window.destination fit))
  obtain ⟨jump,t,tr,post,c,img,ret,sp,copied⟩ :=
    copy_resume proof start pc target rights.aligned rights.zca entry sep
  rw [addr,size] at ret
  rw [addr,fromSrc,size] at copied
  exact ⟨jump,t,tr,post,c,img,ret,sp,data.written copied⟩

end Discv5.PacketEncode.RISCV64
