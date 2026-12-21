import ImportedProofs.Secp256k1Sign.InitPartial

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt StateInput)
open RecordBuild.Change (next full)
open RecordBuild.Change (Same window Ordered Rows ReadByte slots)
open EntrySet (Entry)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul nodeId

variable {m n : Memory} {p : Address} {c : Config} {d : Fn}
  {xs ws : List Entry} {rc : Option Address} {source current : ReadByte}

structure Applied (m n : Memory) (p : Address) (xs ws : List Entry) (rc : Option Address) : Prop where
  status : rc = some (if full ⟨0,xs⟩ ws then 1 else 0)
  updated : Update xs ws (stateAt m p) (stateAt n p)
    (if full ⟨0,xs⟩ ws then 1 else 0) (BitVec.ofNat 64 (next ⟨0,xs⟩ ws).entries.length)
  rows : ∃ read, Rows read p (next ⟨0,xs⟩ ws).entries ∧
    ∀ i, 496 ≤ i → i < 2040 → window read p i = stateAt n p i

theorem applied (call : RecordBuild.Change.Update ⟨0,xs⟩ ws source current p rc)
    (before : Same (window source p) (stateAt m p))
    (after : Same (window current p) (stateAt n p)) : Applied m n p xs ws rc := by
  obtain ⟨count,result,encoded,frame⟩ := call.effect
  have prior : SameSlots (slots (window source p)) (slots (stateAt m p)) := before.slots_eq
  have fresh : SameSlots (slots (window current p)) (slots (stateAt n p)) := after.slots_eq
  refine ⟨result.code,⟨⟨rfl,rfl,?_⟩,?_,?_⟩,current,call.active,fun i _ hi => after i (by omega)⟩
  · intro i hi j hj
    exact (fresh i hi j hj).symm.trans
      ((result.bytes i hi j hj).trans (prior.update xs ws i hi j hj))
  · intro i hi
    rw [← result.size]
    exact (after _ (by omega)).symm.trans (encoded i hi)
  · intro i hi away
    exact (after i hi).symm.trans ((frame i hi away).trans (before i hi))

theorem Applied.advance (call : Applied m n p xs ws rc)
    (before : PartialTable m p c d xs)
    (valid : Ordered ⟨c.seq,(next ⟨0,xs⟩ ws).entries⟩) :
    PartialTable n p c d (next ⟨0,xs⟩ ws).entries := by
  obtain ⟨_,rows,same⟩ := call.rows
  exact before.extend valid call.updated rfl rows same

theorem Applied.identity (call : Applied m n p [] [idEntry] rc)
    (before : Blank (stateAt m p) (start c d ByteArray.empty).fields) :
    rc = some 0 ∧ PartialTable n p c d [idEntry] :=
  ⟨call.status,call.advance before.table (identity_order c)⟩

theorem Applied.publicKey (call : Applied m n p [idEntry] [publicEntry d] rc)
    (ok : c.scalar = some d) (before : PartialTable m p c d [idEntry]) :
    rc = some 0 ∧ PartialTable n p c d [idEntry,publicEntry d] := by
  have eq : (next ⟨0,[idEntry]⟩ [publicEntry d]).entries = [idEntry,publicEntry d] := by
    simp only [next,RecordBuild.Change.singleton,insert_public]
  refine ⟨?_,?_⟩
  · have status := call.status
    simp only [full,RecordBuild.Change.singleton,insert_public] at status
    exact status
  · rw [← eq]
    apply call.advance before
    rw [eq]
    exact public_order ok

theorem Applied.endpoint {s t : Memory} {ra rb : Option Address}
    (call : Applied m n p [idEntry,publicEntry d] c.writes rc)
    (ok : c.scalar = some d) (blank : Blank (stateAt s p) (start c d ByteArray.empty).fields)
    (first : Applied s t p [] [idEntry] ra)
    (second : Applied t m p [idEntry] [publicEntry d] rb) :
    rc = some 0 ∧ Same (stateAt n p) (stage c d) ∧ StateInput n p (c.record d) c.key := by
  obtain ⟨_,_,success,_,bytes⟩ := staged ok blank first.updated second.updated call.updated
  obtain ⟨_,rows,kept⟩ := call.rows
  exact ⟨call.status.trans (congrArg some success),bytes,build_input ok bytes rows kept⟩

end Discv5.Init
