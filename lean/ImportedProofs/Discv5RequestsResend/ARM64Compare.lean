import Equal.Discv5ByteEqualARM64
import ImportedProofs.Discv5RequestsResend.Fields
import ImportedProofs.Discv5RequestsResend.ARM64Cross
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


open Discv5.Model.ByteEqual.ARM64
open Discv5.Requirements.ByteEqual.ARM64

variable {k : Fin 32} {off : Nat}

structure CompareMapping (s : State) (image : Address → Prop) : Prop where
  loaded : Model.ByteEqual.ARM64.ImageLoaded s.pc s.mem
  codeExtentValid : (codeExtent s).Valid
  leftReadable : readable s.mem (left s) (count s)
  rightReadable : readable s.mem (right s) (count s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  returnOutside : ∀ site : Fin 11, returnPC s ≠ s.pc + BitVec.ofNat 64 (4 * site.val)
  text : ∀ q, (codeExtent s).Contains q → image q

structure Comparing (l : Layout) (j k : Fin 32) (off : Nat) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = l.sp
  fit : off + 32 ≤ 104
  first : Requirements.ByteEqual.ARM64.left s = (field l j off).base
  second : Requirements.ByteEqual.ARM64.right s = (field l k off).base
  size : Requirements.ByteEqual.ARM64.count s = 32
  live : s.status = .Running

namespace Comparing
variable (d : Comparing l j k off s)
include d

theorem enter (g : Space l i code) (b : CompareMapping s code) :
    Requirements.ByteEqual.ARM64.Entry s := by
  have a : (leftExtent s).Valid := by
    rw [leftExtent,d.first,d.size]; exact field_valid g.valid j d.fit
  have c : (rightExtent s).Valid := by
    rw [rightExtent,d.second,d.size]; exact field_valid g.valid k d.fit
  have align : l.sp.toNat % 16 = 0 := by rw [g.valid.stackAlign,Layout.linkBytes,d.arch]; rfl
  exact ⟨b.loaded,b.codeExtentValid,d.live,a,c,b.leftReadable,b.rightReadable,
    by rw [d.sp]; exact align,b.returnAligned,b.returnExecutable,b.returnOutside⟩

theorem value {xs} (e : Requirements.ByteEqual.ARM64.Entry s) (run : Requirements.ByteEqual.ARM64.Completed s t xs) :
    t.regs.read 0#5 = pair s.mem l j k off := by
  have v := ARM64.discv5_equal.equal.reference s t xs e run
  rw [referenceResult,d.first,d.second,d.size] at v
  exact v

end Comparing

end Discv5.RequestsResend.ARM64
