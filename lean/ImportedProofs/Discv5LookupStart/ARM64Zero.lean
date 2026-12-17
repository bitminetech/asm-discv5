import ImportedProofs.Discv5LookupStart.ARM64Restore
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State}

theorem ZeroArgs.dest (arg : ZeroArgs l k u) :
    Zero.ARM64.destination u = (lookupArea l k).base ∧ Zero.ARM64.size u = 1848 := by
  refine ⟨arg.first,?_⟩
  unfold Zero.ARM64.size
  change (u.readReg64 (.gpr 1)).toNat = _
  rw [arg.second]
  rfl

theorem zero_entry (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29))
    (arg : ZeroArgs l k u) (b : RequestStart.ARM64.ClearMapping u (reserve l code)) : Zero.ARM64.Entry u := by
  have g := o.space
  have region := lookup_inside g.valid k
  have align := (call.bounds o).2.1
  obtain ⟨ptr,size⟩ := arg.dest
  have ok : Region.Valid ⟨Zero.ARM64.destination u,Zero.ARM64.size u⟩ := by
    rw [ptr,size]; exact region.1
  refine ⟨⟨⟨b.loaded,call.live,b.external⟩,rfl,b.write,?_⟩,b.valid,ok,align,b.aligned,b.resume⟩
  intro q a put
  have hit := MsgFinish.ARM64.within_implies_contains ok put
  rw [ptr,size] at hit
  exact (g.text q (b.text q (MsgFinish.ARM64.within_implies_contains b.valid a))).2
    (.inr (.inl (region.2 q hit)))

theorem zero_write {xs} (o : Start l i book d code initial) (arg : ZeroArgs l k u)
    (en : Zero.ARM64.Entry u) (run : Zero.ARM64.Completed u t xs) :
    (∀ j < 1848, t.mem.read8 ((lookupArea l k).base+BitVec.ofNat 64 j) = 0) ∧
    (∀ q, Reply.footprint l (reserve l code) q → ¬(lookupArea l k).Contains q →
      t.mem.read8 q = u.mem.read8 q) := by
  have written := (ARM64.discv5_zero.equal.reference u t xs en run).2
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

end Discv5.LookupStart.ARM64
