import ImportedProofs.Discv5OnHandshake.RecordBytes
import ImportedProofs.Discv5OnAddNode.Decision

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout)
open OnMessagePacket (Retained retained_outside saves_inside saves_private)
open PacketEncode (SameBytes)

def RecordFrame (l : Layout) (m n : Memory) :=
  ∀ a, Retained l a → ¬(arena l).Contains a → ¬(publication l).Contains a → n.read8 a = m.read8 a

def RecordResult (l : Layout) (i : Input) (code : Word) (n : Memory) :=
  OnAddNode.Decoded i.record code (field n (publication l).base)

variable {l : Layout} {msg : SendMessage.Input} {m n : Memory} {i : Input} {code : Word}

theorem RecordFrame.saved (v : l.Valid msg) (h : RecordFrame l m n) :
    SameBytes m n (OnMessagePacket.saves l) := by
  have regions := record_areas v 0 (by decide)
  refine ⟨(saves_inside v).1,?_⟩
  intro a hit
  exact h a (.inr hit) (fun x => saves_private v hit (.inl (regions.scratch.2 a x)))
    (fun x => saves_private v hit (.inl (regions.output.2 a x)))

theorem RecordFrame.embeddedAt (v : l.Valid msg) (dec : Decoded i) (h : RecordFrame l m n)
    (raw : EmbeddedAt l i m) : EmbeddedAt l i n := by
  have regions := record_areas v 0 (by decide)
  exact raw.preserve v dec (fun a hit => h a (.inl (.inl (regions.record.2 a hit)))
    (fun x => regions.recordScratch a ⟨hit,x⟩) (fun x => regions.recordOutput a ⟨hit,x⟩))

theorem RecordResult.failed (out : RecordResult l i code n) (bad : code ≠ 0)
    (present : i.record.size ≠ 0) (dec : Decoded i) : resolve i = none := by
  have skip := OnAddNode.Decoded.skip out bad
  rw [resolve,if_neg present]
  cases eq : ENRDecode.reference 10240 i.record with
  | checked r =>
    have sel : OnAddNode.accepted i.record = some r := selected_record dec eq
    rw [sel] at skip
    contradiction
  | _ => rfl

theorem RecordResult.checked (out : RecordResult l i code n) (ok : code = 0)
    (dec : Decoded i) :
    ∃ r, ENRDecode.reference 10240 i.record = .checked r ∧
      OnAddNode.Published (field n (publication l).base) r := by
  obtain ⟨r,good,pub⟩ := OnAddNode.Decoded.admit out ok
  refine ⟨r,?_,pub⟩
  rw [OnAddNode.accepted,OnAddNode.selected,if_neg (Nat.not_lt.mpr dec.record_size.2)] at good
  change (match ENRDecode.reference 10240 i.record with
    | .checked s => some s
    | _ => none) = some r at good
  cases eq : ENRDecode.reference 10240 i.record <;> rw [eq] at good <;> first
    | contradiction
    | exact congrArg ENRDecode.Outcome.checked (Option.some.inj good)

end Discv5.OnHandshake
