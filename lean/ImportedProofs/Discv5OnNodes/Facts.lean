import ImportedProofs.Discv5OnNodes.Route

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {i : Input} {a : Query} {j : Nat} {xs : List Item} {p : Packet}
variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory}

def Selected (i : Input) :=
  accept i = some ⟨reported i,(entries i.query).getD [],indexOf i⟩

theorem present_value {α : Type} {value : Option α} (fallback : α) (live : value ≠ none) :
    value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some v => rfl

theorem accepted (h : accept i = some p) :
    i.id.length = 8 ∧ number i.query 1 = some p.count ∧ entries i.query = some p.records ∧
      matched i = some p.request := by
  unfold accept at h
  split at h
  · contradiction
  · rename_i ok
    cases size : number i.query 1 with
    | none => rw [size] at h; contradiction
    | some total =>
      cases list : entries i.query with
      | none => simp only [size,bind,Option.bind,list] at h; contradiction
      | some records =>
        cases hit : matched i with
        | none => simp only [size,bind,Option.bind,list,hit] at h; contradiction
        | some slot =>
          simp only [size,list,hit,bind,Option.bind,Option.some.injEq] at h
          subst p
          exact ⟨not_not.mp ok,rfl,rfl,rfl⟩

theorem select_request (full : i.id.length = 8) (size : number i.query 1 ≠ none)
    (list : entries i.query ≠ none) (hit : matched i ≠ none) : Selected i := by
  have f : number i.query 1 = some (reported i) := present_value _ size
  let xs := (entries i.query).getD []
  have g : entries i.query = some xs := present_value [] list
  have h : matched i = some (indexOf i) := present_value _ hit
  unfold Selected accept
  rw [if_neg (not_not.mpr full),f]
  change (entries i.query).bind (fun ys => (matched i).bind (fun j => some (Packet.mk (reported i) ys j))) = some (Packet.mk (reported i) xs (indexOf i))
  rw [g,h]
  rfl

theorem not_selected (bad : i.id.length ≠ 8 ∨ number i.query 1 = none ∨
    entries i.query = none ∨ matched i = none) : accept i = none := by
  cases e : accept i with
  | none => rfl
  | some packet =>
    obtain ⟨full,size,list,matchOk⟩ := accepted e
    rcases bad with no|no|no|no
    · contradiction
    · rw [no] at size; contradiction
    · rw [no] at list; contradiction
    · rw [no] at matchOk; contradiction

theorem Selected.index (h : Selected i) : indexOf i < 32 :=
  (matched_valid (accepted h).2.2.2).1

theorem Selected.plan (h : Selected i) :
    reference i = some ⟨indexOf i, selected i, visits (start i.query) ((entries i.query).getD []),
      receipt (chosen i) (reported i) i.now⟩ := by
  rw [reference,h]
  rfl

theorem kind_eq (h : Decoded m l a) (live : field l a 2 ≠ 0#64) :
    m.read64 (field l a 2) = 2#64 ↔ entries a ≠ none := by
  cases e : a.children[2]? with
  | none => exact False.elim (live (OnPong.field_missing l (r := 2) e))
  | some x =>
    rw [(h.child 2 x e).2.kind]
    cases x <;> simp [describe,entries,e]

theorem root_eq (ok : entries a = some xs) (l : Layout) :
    field l a 2 = location l a (first a 2) :=
  OnPong.field_hit l (r := 2) (entries_iff.mp ok)

theorem span_eq (h : Decoded m l a) (ok : entries a = some xs) :
    m.read64 (field l a 2 + 24#64) = BitVec.ofNat 64 (1 + childrenRecords xs) := by
  rw [root_eq ok]
  have tail := h.widths
  have hit := entries_iff.mp ok
  change EncodedTail (counts l a m) 1 (a.children.map subtreeRecords) at tail
  change counts l a m (1 + ((a.children.take 2).map subtreeRecords).sum) = _
  generalize a.children = ys at hit tail ⊢
  cases ys with
  | nil => contradiction
  | cons x rest =>
    cases rest with
    | nil => contradiction
    | cons y more =>
      cases more with
      | nil => contradiction
      | cons z zs =>
        have eq : z = .list xs := Option.some.inj hit
        subst z
        simp only [List.map_cons,EncodedTail] at tail
        simpa [subtreeRecords,Nat.add_assoc] using tail.2.2.1

end Discv5.OnNodes
