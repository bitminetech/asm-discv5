import ImportedProofs.Discv5RequestDispatch.Transfer
import ImportedProofs.Discv5RequestDispatch.X86_64Sent

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

variable {code : Address → Prop} {dst fromAddr : Word} {n : Nat}

def copyAuthority (a : MsgFinish.X86_64.Authority) : Copy.X86_64.Grants :=
  ⟨a.executable,a.readable,a.writable⟩

structure CopyMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : Copy.X86_64.ImageLoaded s.rip s.mem
  valid : (Copy.X86_64.code s).Valid
  text : ∀ q, (Copy.X86_64.code s).Contains q → image q
  canonicalBack : canonical (Copy.X86_64.continuation s) = true
  external : ¬ (Copy.X86_64.code s).Contains (Copy.X86_64.continuation s)
  resume : auth.executable (Copy.X86_64.continuation s)
  fetch : ∀ q, (Copy.X86_64.code s).Contains q → auth.executable q
  read : ∀ q, (Copy.X86_64.source s).Contains q → auth.readable q
  stack : ∀ q, (Copy.X86_64.stack s).Contains q → auth.readable q
  write : ∀ q, (Copy.X86_64.destination s).Contains q → auth.writable q

structure CopyArgs (l : Layout) (dst fromAddr : Word) (n : Nat) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = l.sp
  live : s.ms = none
  direction : s.flags.df = false
  ptr : s.regs.rdi = dst
  src : s.regs.rsi = fromAddr
  length : s.regs.rdx.toNat = n

private theorem copy_view (s : Cpu) (q : Address) (n : Nat) :
    Copy.X86_64.readBytes s.mem q n = Copy.ARM64.readBytes (byteView s.mem) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.X86_64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace CopyArgs
variable (h : CopyArgs l dst fromAddr n s) (d : Transfer l dst fromAddr n) (g : Space l i code)
include h

theorem output : Copy.X86_64.destination s = ⟨dst,n⟩ := by
  rw [Copy.X86_64.destination,h.length,h.ptr]

theorem input : Copy.X86_64.source s = ⟨fromAddr,n⟩ := by
  rw [Copy.X86_64.source,h.length,h.src]

include g d in
theorem enter (m : CopyMapping auth s code) :
    Copy.X86_64.Entry (copyAuthority auth) s := by
  have slot : SendMessage.Within (⟨l.sp,8⟩ : Crypto.Baseline.Region) l.stack := by
    have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
    have a := g.stackAt_in (off := 0) (n := 8) (Nat.zero_le _) (by omega)
    simpa only [stackAt,BitVec.sub_zero,BitVec.ofNat_eq_ofNat] using a
  refine ⟨m.loaded,h.live,h.direction,m.valid,?_,?_,by rw [Copy.X86_64.stack,h.sp]; exact slot.1,?_,?_,?_,by rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl,m.canonicalBack,
    m.external,m.resume,m.fetch,m.read,m.stack,m.write⟩
  · rw [h.input]; exact d.input
  · rw [h.output]; exact d.output.1
  · rw [h.input,h.output]; exact fun q a b => d.apart q ⟨a,b⟩
  · rw [h.output]; exact d.text g m.text
  · rw [h.output,Copy.X86_64.stack,h.sp]
    intro q hit put
    exact g.valid.stackState q ⟨slot.2 q hit,d.output.2 q put⟩

theorem effect {xs} (entry : Copy.X86_64.Entry (copyAuthority auth) s)
    (run : Copy.X86_64.Completed s t xs) :
    Copied l code dst fromAddr n (byteView s.mem) (byteView t.mem) := by
  have safe := X86_64.discv5_copy.equal.memorySafety (copyAuthority auth) s t xs entry run
  have written := X86_64.discv5_copy.equal.reference (copyAuthority auth) s t xs entry run
  rw [h.ptr,h.src,h.length,copy_view,copy_view] at written
  refine ⟨written.1,?_⟩
  intro q _ miss
  exact safe.2 q (by rw [h.output]; exact miss)

end CopyArgs

end Discv5.RequestDispatch.X86_64
