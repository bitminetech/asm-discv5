import ImportedProofs.Secp256k1Sign.RecordChangeDecision

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Arm64 (Memory)
open Discv5.EntrySet (Entry)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {m : Memory}
    {base rc : Address} {source current : ReadByte} {saved : StateBytes}

theorem original_sequence (data : StateInput m base x sk) : Sequence (stateAt m base) x.seq := by
  intro j hj
  rw [stateAt,BitVec.ofNat_add,← BitVec.add_assoc,← data.sequence]
  exact read_count m (base+104) j hj

theorem original_count (data : StateInput m base x sk)
    (stable : Same (window source base) (stateAt m base))
    (w : Address) (read : ∀ j < 8, window source base (496+j) = Action.littleByte w j) :
    w.toNat = x.entries.length := by
  rw [← data.count,encoded_count w (fun j hj => (stable _ (by omega)).symm.trans (read j hj))]

theorem original_rows (data : StateInput m base x sk)
    (stable : Same (window source base) (stateAt m base)) : Rows source base x.entries := by
  intro i hi
  obtain ⟨k,v,key,value⟩ := data.entries i hi
  have bound : x.entries.length ≤ 16 := data.valid.1
  obtain ⟨_,hk,hv⟩ := data.valid.2 x.entries[i] (List.getElem_mem hi)
  change x.entries[i].key.length ≤ 16 at hk
  change x.entries[i].value.length ≤ 64 at hv
  have pos : 504 ≤ slot i ∧ slot i + 96 ≤ 2040 := by
    unfold slot EntrySet.entriesOffset EntrySet.slotSize
    omega
  have first : source (location base i) = m.read8 (location base i) := stable _ (by omega)
  have second : source (location base i + 1) = m.read8 (location base i + 1) := by
    simpa only [location,window,stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using
      stable (slot i+1) (by omega)
  have same : ∀ j, 496 ≤ j → j < 2040 → window source base j = stateAt m base j :=
    fun j _ hj => stable j (by omega)
  rw [row,first,second,k,v,field_eq (i := slot i+8) (base := base)
    (by rw [location,BitVec.ofNat_add,← BitVec.add_assoc];rfl) (by omega) (by omega) same,
    field_eq (i := slot i+24) (base := base)
    (by rw [location,BitVec.ofNat_add,← BitVec.add_assoc];rfl) (by omega) (by omega) same,key,value]

theorem original_table (data : StateInput m base x sk)
    (stable : Same (window source base) (stateAt m base))
    (f : Nat → Entry) (read : ∀ i, f i = row source (location base i)) :
    (List.range x.entries.length).map f = x.entries := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,read,original_rows data stable i hj]

theorem original_decision (data : StateInput m base x sk)
    (order : x.entries.Pairwise SetEndpoint.KeyBefore) (valid : req.Valid)
    (snapshot : Snapshot (stateAt m base) saved)
    (stable : Same (window source base) (stateAt m base))
    (setter : Update x req.writes source current base (some rc)) :
    Decision x req sk (stateAt m base) saved source current base rc :=
  ⟨⟨data.valid,order⟩,valid,original_sequence data,snapshot,
    Same.secret (current := m.read8) stable data.secret,stable,setter⟩

end Discv5.RecordBuild.Change
