import ImportedProofs.Discv5OnPong.Move
import ImportedProofs.Discv5OnPong.X86_64ActionPost
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

structure CopyMapping (auth : Copy.X86_64.Grants) (s : Cpu) (image : Address → Prop) : Prop where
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

structure CopyArgs (dst fromAddr : Word) (n : Nat) (s : Cpu) : Prop where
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
variable {u : Cpu} {back fromAddr : Word} {off : Nat}
variable (h : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n) (v : l.Valid d) (bound : Bounds l code)
include h

theorem output : Copy.X86_64.destination u = ⟨(baseAt l d off),n⟩ := by
  rw [Copy.X86_64.destination,h.length,h.ptr]

theorem input : Copy.X86_64.source u = ⟨fromAddr,n⟩ := by
  rw [Copy.X86_64.source,h.length,h.src]


include mv in
theorem enter {g : Copy.X86_64.Grants} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .copy) back)
    (m : CopyMapping g u code) :
    Copy.X86_64.Entry g u := by
  have v := o.before.valid
  refine ⟨m.loaded,call.live,call.direction,m.valid,?_,?_,(call.link o).1,?_,?_,?_,(call.bounds o).2.1,m.canonicalBack,
    m.external,m.resume,m.fetch,m.read,m.stack,m.write⟩
  · rw [h.input]; exact mv.input.1
  · rw [h.output]; exact (mv.output v).1
  · rw [h.input,h.output]; exact fun q a b => mv.apart v q ⟨a,b⟩
  · rw [h.output]; exact mv.text v o.envelope m.text
  · rw [h.output,Copy.X86_64.stack,call.sp]
    intro z hit put
    exact o.envelope.link_free o.retire o.arch (.inr (.inr (.inr ((mv.output v).2 z put)))) hit

theorem effect {g : Copy.X86_64.Grants} {xs} (entry : Copy.X86_64.Entry g u)
    (run : Copy.X86_64.Completed u t xs) :
    Copied l (reserve l code) (baseAt l d off) fromAddr n (byteView u.mem) (byteView t.mem) := by
  have safe := X86_64.discv5_copy.equal.memorySafety g u t xs entry run
  have written := X86_64.discv5_copy.equal.reference g u t xs entry run
  rw [h.ptr,h.src,h.length,copy_view,copy_view] at written
  refine ⟨written.1,?_⟩
  intro q _ miss
  exact safe.2 q (by rw [h.output]; exact miss)

end CopyArgs
end Discv5.OnPong.X86_64
