import ImportedProofs.Discv5OnNodes.X86_64List

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open Bucket.X86_64 (writeN_outside)

theorem spill_range (o : Start l i d code initial) {a : Address}
    (slot : a = top l ∨ a = top l + 8#64) {k : Nat} (small : k < 8) :
    (own l).Contains (a + num k) ∧ (spill l).Contains (a + num k) := by
  have bound : (top l).toNat + 80 ≤ 2^64 := by
    have v := o.envelope.valid
    unfold own at v
    rw [o.arch] at v
    exact v
  have fits : (spill l).Valid := by change (top l).toNat + 16 ≤ 2^64; omega
  have inside (j : Nat) (hj : j < 16) :
      (own l).Contains (top l + num j) ∧ (spill l).Contains (top l + num j) :=
    ⟨in_word o.envelope.valid (j := j) (by unfold own; rw [o.arch]; change j < 80; omega),
      in_word fits hj⟩
  rcases slot with rfl|rfl
  · exact inside k (by omega)
  · rw [BitVec.add_assoc]
    change (own l).Contains (top l + (num 8 + num k)) ∧ (spill l).Contains (top l + (num 8 + num k))
    unfold num
    rw [← BitVec.ofNat_add]
    exact inside _ (by omega)

theorem spill_separate (o : Start l i d code initial) {a : Address}
    (slot : a = top l ∨ a = top l + 8#64) :
    ∀ k < 8, ¬ (callerCode initial).Contains (a + num k) :=
  fun _ hk hit => o.envelope.separate _ (o.image _ hit) (spill_range o slot hk).1

theorem spill_pin (o : Start l i d code initial) {a pc back : Address}
    (slot : a = top l ∨ a = top l + 8#64) (v : Word)
    (h : Pinned l code initial pc s) (clean : Unchanged l (byteView initial.mem) (byteView s.mem)) :
    Pinned l code initial back (putWord s back a v) ∧
    Unchanged l (byteView initial.mem) (byteView (putWord s back a v).mem) ∧
    (byteView (putWord s back a v).mem).read64 a = v := by
  refine ⟨⟨rfl,h.sp,h.work,h.fixed,h.live,?_⟩,?_,?_⟩
  · intro q hit
    refine Eq.trans ?_ (h.frame q hit)
    apply writeN_outside s.mem a q v 8
    intro k hk eq
    obtain ⟨ownHit,spillHit⟩ := spill_range o slot hk
    subst q
    exact hit.elim (fun codeHit => o.envelope.separate _ codeHit ownHit) (fun other => other.2 spillHit)
  · intro q hit
    refine Eq.trans ?_ (clean q hit)
    apply writeN_outside s.mem a q v 8
    intro k hk eq
    subst q
    exact (o.envelope.data hit).2 (spill_range o slot hk).1
  · rw [← byteView_read64]
    exact read_write_word _ _ _

theorem saveCount_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .saveCount s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .saveCount) s (Inv l i d code initial .recordsField) := by
  obtain ⟨h,clean,full,decoded,value⟩ := w
  obtain ⟨path,_⟩ := takeTotal_run o.entry (h.cursor o guard)
    ((BitVec.add_zero _).trans h.sp) value
    (spill_separate o (.inl rfl))
  obtain ⟨pin,data,word⟩ := spill_pin (back := sitePC initial.rip 18) o (.inl rfl) (reported i) h clean
  exact local_step path (by intro e; cases e) ⟨pin,data,full,decoded,word⟩

theorem away_byte (mem : Mem) (a q val : Word)
    (safe : ∀ k < 8, q ≠ a + num k) :
    (byteView (mem.writeSize .q a val)).read8 q = (byteView mem).read8 q :=
  writeN_outside mem a q val 8 safe

theorem save_other (o : Start l i d code initial) (mem : Mem) (val : Word) :
    (byteView (mem.writeSize .q (top l+8#64) val)).read64 (top l) =
    (byteView mem).read64 (top l) := by
  have bound : (top l).toNat + 80 ≤ 2^64 := by
    have v := o.envelope.valid
    unfold own at v
    rw [o.arch] at v
    exact v
  have same : SameBytes (byteView mem)
      (byteView (mem.writeSize .q (top l+8#64) val)) ⟨top l,8⟩ := by
    refine ⟨by change (top l).toNat + 8 ≤ 2^64; omega,?_⟩
    intro q hit
    refine away_byte mem (top l+8#64) q val ?_
    intro k hk eq
    have high : q.toNat < (top l).toNat + 8 := hit.2
    have add : 8#64 + num k = num (8+k) := num_add 8 k
    rw [eq,BitVec.add_assoc,add,BitVec.toNat_add,num_nat (by omega)] at high
    omega
  exact same.first (by change 8 ≤ 8; decide)

theorem saveRoot_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .saveRoot s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .saveRoot) s (Inv l i d code initial .loadId) := by
  obtain ⟨h,clean,full,decoded,list,count,value⟩ := w
  obtain ⟨path,_⟩ := saveList_run o.entry (h.cursor o guard)
    (congrArg (· + 8#64) h.sp) value (spill_separate o (.inr rfl))
  obtain ⟨pin,data,word⟩ := spill_pin (back := sitePC initial.rip 26) o (.inr rfl)
    (field l i.query 2) h clean
  apply local_step path (by intro e; cases e)
  refine ⟨pin,data,full,decoded,list,?_,word⟩
  exact (save_other o s.mem (field l i.query 2)).trans count

end Discv5.OnNodes.X86_64
