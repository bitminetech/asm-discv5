import ImportedProofs.Discv5NodesSend.Transfer
import ImportedProofs.Discv5NodesSend.X86_64Record

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {rec : Record} {a : Id}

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

structure CopyArgs (l : Layout) (a : Id) (rec : Record) (s : Cpu) : Prop extends AtChild l s where
  ptr : s.regs.rdi = atField l a.length
  src : s.regs.rsi = rec.ptr l
  count : s.regs.rdx = rec.size
  lease : Lease l (byteView s.mem) rec

private theorem copy_view (s : Cpu) (q : Address) (n : Nat) :
    Copy.X86_64.readBytes s.mem q n = Copy.ARM64.readBytes (byteView s.mem) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.X86_64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace CopyArgs
variable (h : CopyArgs l a rec s) (g : Space l i r code) (out : Slice l code a rec.bytes)
include h

theorem output : Copy.X86_64.destination s = ⟨atField l a.length,rec.bytes.length⟩ := by
  rw [Copy.X86_64.destination,h.count,h.lease.size_eq,h.ptr]

theorem input : Copy.X86_64.source s = recordSpan l rec := by
  rw [Copy.X86_64.source,h.count,h.lease.size_eq,h.src]
  rfl

include g out in
theorem enter (m : CopyMapping auth s code) :
    Copy.X86_64.Entry (copyAuthority auth) s := by
  refine ⟨m.loaded,h.live,h.direction,m.valid,?_,?_,h.slot g,?_,?_,?_,h.align g,m.canonicalBack,
    m.external,m.resume,m.fetch,m.read,m.stack,m.write⟩
  · rw [h.input]; exact (h.lease.source g.inner.valid).1
  · rw [h.output]; exact out.inside.1
  · rw [h.input,h.output]; exact h.lease.separate g.inner.valid out
  · rw [h.output]; exact out.separate m.text
  · rw [h.output,Copy.X86_64.stack,h.sp]
    intro q hit put
    exact out.stack _ (.inl (return_in g h.arch hit)) put

theorem effect {xs} (entry : Copy.X86_64.Entry (copyAuthority auth) s)
    (run : Copy.X86_64.Completed s t xs) :
    t.regs.rax = atField l (a ++ rec.bytes).length ∧
    Appended l code a rec.bytes (byteView s.mem) (byteView t.mem) := by
  have safe := links.copy.memorySafety (copyAuthority auth) s t xs entry run
  have written := links.copy.reference (copyAuthority auth) s t xs entry run
  rw [h.ptr,h.src,h.count,h.lease.size_eq,copy_view,copy_view,h.lease.data] at written
  refine ⟨?_,copied written.1,?_⟩
  · rw [← advance]; exact written.2
  · intro q _ _ miss
    exact safe.2 q (by rw [h.output]; exact miss)

end CopyArgs
end Discv5.NodesSend.X86_64
