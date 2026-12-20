import ImportedProofs.Secp256k1Sign.RecordChangeStart

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.SetEndpoint (rawUpdate)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {x : Input} {req : Request} {sk : Vector UInt8 32}
    {before after saved backup prior final : StateBytes} {used capacity : Nat}
    {rc : Address} {source current : ReadByte} {base : Address}

theorem Update.reject (h : Update x req.writes source current base (some rc))
    (bad : rc ≠ 0) (frame : Same (window source base) before)
    (journal : Snapshot before saved) :
    Rejection x req sk before saved (window current base) := by
  obtain ⟨count,setter,bytes,stable⟩ := h.effect
  have tables : TablesAgree (rawUpdate x.entries (slots (window source base)) req.writes)
      (rawUpdate x.entries (slots before) req.writes) :=
    TablesAgree.fold (a := ⟨false,x.entries,slots (window source base)⟩)
      (b := ⟨false,x.entries,slots before⟩) ⟨rfl,frame.slots_eq⟩ req.writes
  exact .table ⟨setter.code,setter.size,fun i hi j hj =>
    (setter.bytes i hi j hj).trans (tables.2 i hi j hj)⟩ bytes
    (fun i hi off => (stable i hi off).trans (frame i hi)) (fun e => bad (Option.some.inj e)) journal

theorem Resume.move (h : Resume before saved x req.writes sk capacity used after rc)
    (frame : Same prior after) :
    Resume before saved x req.writes sk capacity used prior rc := by
  constructor
  · intro bad
    obtain ⟨empty,seq,undo⟩ := h.1 bad
    refine ⟨empty,seq.kept (fun i hi _ => frame i hi),fun a b dec restore => undo a b ?_ restore⟩
    intro i hi
    rw [dec i hi]
    simp only [writeSeq,frame i hi]
  · intro ok
    obtain ⟨bs,sig,yes,small,same,encoded,fit,space⟩ := h.2 ok
    exact ⟨bs,sig,yes,small,frame.trans same,encoded,fit,space⟩

theorem Rejection.move (h : Rejection x req sk before saved prior)
    (frame : Same after prior) (copy : ∀ i < 1544, backup i = saved i) :
    Rejection x req sk before backup after := by
  cases h with
  | table setter encoded stable bad snap =>
    refine .table ⟨setter.code,setter.size,?_⟩ (fun j hj =>
      (frame _ (by omega)).trans (encoded j hj))
      (fun i hi off => (frame i hi).trans (stable i hi off)) bad
      (fun i hi => (copy i hi).trans (snap i hi))
    intro i hi j hj
    exact (congrArg UInt8.ofBitVec (frame _ (by omega))).trans (setter.bytes i hi j hj)
  | build resumed bad dec =>
    refine .build ⟨?_,resumed.2⟩ bad (frame.trans dec)
    intro failed
    obtain ⟨empty,seq,undo⟩ := resumed.1 failed
    refine ⟨empty,seq,fun a b sub restore => undo a b sub ?_⟩
    intro i hi
    rw [restore i hi]
    split
    · exact copy _ (by omega)
    · rfl

theorem Outcome.move {key : Fn} {emitted : Option EmitRecord.Record}
    (h : Outcome x req sk key before after used emitted) (frame : Same final after) :
    Outcome x req sk key before final used emitted := by
  refine ⟨frame.trans h.exactState,h.agreement,h.ordered,fun no => ?_⟩
  obtain ⟨same,old⟩ := h.rollback no
  exact ⟨same,frame.trans old⟩

end Discv5.RecordBuild.Change
