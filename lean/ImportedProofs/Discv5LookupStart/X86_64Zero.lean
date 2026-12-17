import ImportedProofs.Discv5LookupStart.X86_64Restore
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Cpu}

theorem ZeroArgs.dest (arg : ZeroArgs l k u) :
    u.regs.rdi = (lookupArea l k).base ∧ u.regs.rsi.toNat = 1848 := by
  refine ⟨arg.first,?_⟩
  rw [arg.second]
  rfl

theorem zero_entry (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.rip 22) s)
    (call : Handoff l code s u (childPC initial.rip .zero) (sitePC initial.rip 25))
    (arg : ZeroArgs l k u) (b : RequestStart.X86_64.ClearMapping auth u (reserve l code)) : Zero.X86_64.Entry (RequestStart.X86_64.zeroAuthority auth) u := by
  have g := o.space
  have region := lookup_inside g.valid k
  have align := (call.bounds o).2.1
  obtain ⟨ptr,size⟩ := arg.dest
  have dst : Zero.X86_64.outputExtent u = native (lookupArea l k) := by
    rw [Zero.X86_64.outputExtent,ptr,size]; rfl
  have slot := call.link o
  refine ⟨b.loaded,call.live,call.direction o parent.toPinned,b.valid,?_,?_,?_,?_,align,
    b.canonicalBack,b.resume,b.external,b.fetch,b.write,b.stack⟩
  · rw [dst]; exact region.1
  · exact slot.1
  · rw [dst]
    exact fun q a put => (g.text q (b.text q a)).2 (.inr (.inl (region.2 q put)))
  · rw [dst]
    exact fun q a put => (LookupAdvance.data_region g (.inl (region.2 q put))).2.1 (slot.2 q a)

theorem zero_write {xs} (o : Start l i book d code initial) (arg : ZeroArgs l k u)
    (en : Zero.X86_64.Entry (RequestStart.X86_64.zeroAuthority auth) u) (run : Zero.X86_64.Completed u t xs) :
    (∀ j < 1848, (byteView t.mem).read8 ((lookupArea l k).base+BitVec.ofNat 64 j) = 0) ∧
    (∀ q, Reply.footprint l (reserve l code) q → ¬(lookupArea l k).Contains q →
      (byteView t.mem).read8 q = (byteView u.mem).read8 q) := by
  have written := (X86_64.discv5_zero.equal.reference (RequestStart.X86_64.zeroAuthority auth) u t xs en run).2
  obtain ⟨ptr,size⟩ := arg.dest
  have sub := lookup_inside o.space.valid k
  constructor
  · intro j hj
    have hit := mem_byte sub.1 hj
    have value := written ((lookupArea l k).base+BitVec.ofNat 64 j)
    rw [ptr,size,Zero.reference,if_pos (show (lookupArea l k).base.toNat ≤ ((lookupArea l k).base+BitVec.ofNat 64 j).toNat ∧
      ((lookupArea l k).base+BitVec.ofNat 64 j).toNat < (lookupArea l k).base.toNat + 1848 from hit)] at value
    exact value
  · intro q area miss
    have value := written q
    rw [ptr,size,Zero.reference,if_neg (show ¬ ((lookupArea l k).base.toNat ≤ q.toNat ∧
      q.toNat < (lookupArea l k).base.toNat+1848) from miss)] at value
    exact value

end Discv5.LookupStart.X86_64
