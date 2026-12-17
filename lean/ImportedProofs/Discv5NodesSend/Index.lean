import ImportedProofs.Discv5NodesSend.Transfer

namespace Discv5.NodesSend
open SendMessage (Layout Word)
open Arm64 (Memory)

def index (r : Request) (k : Nat) := BitVec.ofNat 64 (r.start + k)

def assembled (r : Request) (k : Nat) := r.first ++ (r.records.take k).flatMap Record.bytes

variable {r : Request} {l : Layout} {m : Memory} {k : Nat}

theorem Source.index_nat (h : Source m l r) (bound : k ≤ r.records.length) :
    (index r k).toNat = r.start + k := by
  have e := h.range
  unfold Request.stop at e
  rw [index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Source.complete (h : Source m l r) (bound : k ≤ r.records.length) :
    r.hi.toNat ≤ (index r k).toNat ↔ k = r.records.length := by
  rw [h.index_nat bound,Request.hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := h.range; omega)]
  unfold Request.stop
  omega

theorem next_index (r : Request) (k : Nat) : index r k + 1#64 = index r (k+1) := by
  rw [index,index,← Nat.add_assoc,BitVec.ofNat_add (x := r.start + k)]

theorem assembled_step (h : k < r.records.length) :
    assembled r (k+1) = assembled r k ++ r.records[k].bytes := by
  rw [assembled,assembled,List.take_add_one,List.getElem?_eq_getElem h,List.flatMap_append,List.append_assoc]
  simp

theorem assembled_fit (r : Request) (k : Nat) :
    (assembled r k).length ≤ (response r).payload.length := by
  change _ ≤ (r.first ++ r.records.flatMap Record.bytes).length
  have eq : r.records.flatMap Record.bytes =
      (r.records.take k).flatMap Record.bytes ++ (r.records.drop k).flatMap Record.bytes := by
    rw [← List.flatMap_append,List.take_append_drop]
  rw [eq,assembled,List.length_append,List.length_append,List.length_append]
  omega

theorem assembled_space (h : k < r.records.length) :
    (assembled r k).length + r.records[k].bytes.length ≤ (response r).payload.length := by
  have fit := assembled_fit r (k+1)
  rw [assembled_step h,List.length_append] at fit
  exact fit

theorem assembled_done (r : Request) : assembled r r.records.length = (response r).payload := by
  rw [assembled,List.take_length]
  rfl

end Discv5.NodesSend
