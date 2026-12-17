import Equal.Discv5ByteEqualRISCV64
import ImportedProofs.Discv5RequestsResend.Fields
import ImportedProofs.Discv5RequestsResend.RISCV64Cross
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


open Discv5.Model.ByteEqual.RISCV64
open Discv5.Requirements.ByteEqual.RISCV64

variable {k : Fin 32} {off : Nat}

structure CompareMapping (p : Placement) (s : Machine) (image : Address → Prop) : Prop where
  environment : ReplayEnvironment (view p s) s (pc s) (leftExtent s) (rightExtent s)
  codeAlign : (pc s).toNat % entryAlignment = 0
  returnAligned : Sail.BitVec.access (Model.ByteEqual.RISCV64.link s) 0 = 0#1
  returnExecutable : (view p s).executable (Model.ByteEqual.RISCV64.link s)
  returnOutside : ∀ site ∈ Model.ByteEqual.RISCV64.sites, Model.ByteEqual.RISCV64.link s ≠ pc s + BitVec.ofNat 64 site.offset
  text : ∀ q, (codeExtent s).Contains q → image q

structure Comparing (l : Layout) (j k : Fin 32) (off : Nat) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : s.regs.get? .x2 = some l.sp
  fit : off + 32 ≤ 104
  first : Model.ByteEqual.RISCV64.left s = (field l j off).base
  second : Model.ByteEqual.RISCV64.right s = (field l k off).base
  size : Requirements.ByteEqual.RISCV64.count s = 32
  pc : s.regs.get? .PC = some (Model.ByteEqual.RISCV64.pc s)
  a0 : s.regs.get? .x10 = some (Model.ByteEqual.RISCV64.left s)
  a1 : s.regs.get? .x11 = some (Model.ByteEqual.RISCV64.right s)
  a2 : s.regs.get? .x12 = some (Model.ByteEqual.RISCV64.remaining s)
  ra : s.regs.get? .x1 = some (Model.ByteEqual.RISCV64.link s)

namespace Comparing
variable (d : Comparing l j k off s)
include d

theorem enter (g : Space l i code) (b : CompareMapping p s code) :
    Requirements.ByteEqual.RISCV64.Entry (view p s) s := by
  have a : (leftExtent s).Valid := by
    rw [leftExtent,d.first,d.size]; exact field_valid g.valid j d.fit
  have c : (rightExtent s).Valid := by
    rw [rightExtent,d.second,d.size]; exact field_valid g.valid k d.fit
  have align : l.sp.toNat % 16 = 0 := by rw [g.valid.stackAlign,Layout.linkBytes,d.arch]; rfl
  exact ⟨b.environment,b.codeAlign,d.pc,d.a0,d.a1,d.a2,d.ra,a,c,⟨_,d.sp,align⟩,
    b.returnAligned,b.returnExecutable,b.returnOutside⟩

theorem value {xs} (e : Requirements.ByteEqual.RISCV64.Entry (view p s) s) (run : Requirements.ByteEqual.RISCV64.Completed s t xs) :
    t.regs.get? .x10 = some (pair (ramView p s) l j k off) := by
  have v := RISCV64.discv5_equal.equal.reference (view p s) s t xs e run
  rw [referenceResult,d.first,d.second,d.size] at v
  exact v

end Comparing

end Discv5.RequestsResend.RISCV64
