import Equal.Discv5ByteEqualX86_64
import ImportedProofs.Discv5RequestsResend.Fields
import ImportedProofs.Discv5RequestsResend.X86_64Cross
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


open Discv5.Model.ByteEqual.X86_64
open Discv5.Requirements.ByteEqual.X86_64

variable {k : Fin 32} {off : Nat}

def compareAuthority (a : MsgFinish.X86_64.Authority) : Authority := ⟨a.readable,a.executable⟩

structure CompareMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : Model.ByteEqual.X86_64.ImageLoaded s.rip s.mem
  codeExtentValid : (codeExtent s).Valid
  codeExecutable : Executable (compareAuthority auth) (codeExtent s)
  leftReadable : Readable (compareAuthority auth) (leftExtent s)
  rightReadable : Readable (compareAuthority auth) (rightExtent s)
  stackReadable : Readable (compareAuthority auth) (stackExtent s)
  returnCanonical : canonical (returnPC s) = true
  returnExecutable : (compareAuthority auth).exec (returnPC s)
  returnOutside : ∀ site : Fin 14, returnPC s ≠ Model.ByteEqual.X86_64.sitePC s.rip site
  text : ∀ q, (codeExtent s).Contains q → image q

structure Comparing (l : Layout) (j k : Fin 32) (off : Nat) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = l.sp
  fit : off + 32 ≤ 104
  first : Requirements.ByteEqual.X86_64.left s = (field l j off).base
  second : Requirements.ByteEqual.X86_64.right s = (field l k off).base
  size : Requirements.ByteEqual.X86_64.count s = 32
  live : s.ms = none
  df : s.flags.df = false

namespace Comparing
variable (d : Comparing l j k off s)
include d

theorem enter (g : Space l i code) (b : CompareMapping auth s code) :
    Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) s := by
  have a : (leftExtent s).Valid := by
    rw [leftExtent,d.first,d.size]; exact field_valid g.valid j d.fit
  have c : (rightExtent s).Valid := by
    rw [rightExtent,d.second,d.size]; exact field_valid g.valid k d.fit
  have align : l.sp.toNat % 16 = 8 := by rw [g.valid.stackAlign,Layout.linkBytes,d.arch]; rfl
  have room := g.valid.stackTop
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,d.arch]; rfl
  refine ⟨b.loaded,b.codeExtentValid,b.codeExecutable,d.live,a,c,b.leftReadable,b.rightReadable,
    ?_,b.stackReadable,?_,d.df,b.returnCanonical,b.returnExecutable,b.returnOutside⟩
  · rw [stackExtent,Requirements.ByteEqual.X86_64.stack,d.sp]
    rw [link] at room
    exact room
  · rw [Requirements.ByteEqual.X86_64.stack,d.sp]; exact align

theorem value {xs} (e : Requirements.ByteEqual.X86_64.Entry (compareAuthority auth) s) (run : Requirements.ByteEqual.X86_64.Completed s t xs) :
    t.regs.rax = pair (byteView s.mem) l j k off := by
  have v := X86_64.discv5_equal.equal.reference (compareAuthority auth) s t xs e run
  rw [referenceResult,d.first,d.second,d.size] at v
  exact v

end Comparing

end Discv5.RequestsResend.X86_64
