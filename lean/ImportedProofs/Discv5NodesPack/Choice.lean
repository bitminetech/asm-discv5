import ImportedProofs.Discv5NodesPack.Frame

namespace Discv5.NodesPack
open NodesSend (Request Record)

def following (r : Request) (i : SendMessage.Input) (n k : Nat) (ok : Bool) :=
  if ok then Phase.scan n r i (k+1) else Phase.count n r i

structure Choice (r : Request) (k : Nat) (rec : Record) (ok : Bool) : Prop where
  fit : k < r.records.length
  atIndex : r.records[k] = rec
  pass : ok = true → (bytes r k + rec.size).toNat ≤ 1000 ∧ bytes r k + rec.size = bytes r (k+1)
  stop : ok = false → 1000 < (bytes r k + rec.size).toNat ∧ k = width r

variable {r : Request} {k : Nat}

theorem accepted (h : Ready r) (fit : k < width r) :
    Choice r k ((packet r).records.get ⟨k,fit⟩) true := by
  obtain ⟨ok,eq,total,le⟩ := accept_record h fit
  refine ⟨ok,eq,fun _ => ?_,by simp⟩
  have val : bytes r k + ((packet r).records.get ⟨k,fit⟩).size = bytes r (k+1) := by
    rw [bytes,Record.size,← BitVec.ofNat_add,bytes,← total,eq]
    rfl
  refine ⟨?_,val⟩
  rw [val,bytes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact le

theorem rejected {rec : Record} {xs : List Record} (h : Ready r) (e : (rest r).records = rec :: xs) :
    Choice r (width r) rec false := by
  obtain ⟨fit,eq,excess⟩ := reject_record e
  refine ⟨fit,eq,by simp,fun _ => ⟨?_,rfl⟩⟩
  have valid := (packet_valid h).capacity
  rw [← final_size] at valid
  have small := ((rest_ready h).canonical rec (by simp [e])).2
  rw [bytes,Record.size,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact excess

end Discv5.NodesPack
