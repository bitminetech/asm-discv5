import ImportedProofs.Discv5OnPong.Endpoint

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

open RequestMatch (Slot qualifies search)

def SameId (a b : Nat → BitVec 8) := ∀ j < 32, a j = b j

structure Agrees (a b : Slot) : Prop where
  marker : a.marker = b.marker
  kind : a.kind = b.kind
  id : a.requestId = b.requestId
  peer : SameId a.nodeId b.nodeId
  endpoint : SameId a.endpoint b.endpoint

structure Matches (a b : RequestMatch.Query) : Prop where
  kind : a.kind = b.kind
  id : a.requestId = b.requestId
  peer : SameId a.nodeId b.nodeId
  endpoint : SameId a.endpoint b.endpoint

theorem compare_eq {a b c e : Nat → BitVec 8} (h : SameId a b) (g : SameId c e) :
    Reference.byteEqual a c 32 = Reference.byteEqual b e 32 := by
  have same : ((List.range 32).all (fun j => a j == c j)) =
      ((List.range 32).all (fun j => b j == e j)) := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    constructor <;> intro ok j hj <;>
      have hy := ok j hj <;> rw [h j (List.mem_range.mp hj),g j (List.mem_range.mp hj)] at * <;> exact hy
  rw [Reference.byteEqual,Reference.byteEqual,same]

theorem qualifies_eq {a b : Slot} {u w : RequestMatch.Query} (s : Agrees a b)
    (v : Matches u w) : qualifies u a = qualifies w b := by
  unfold qualifies RequestMatch.idMatch RequestMatch.endpointMatch RequestMatch.comparedSize
  rw [s.marker,s.kind,s.id,v.kind,v.id,compare_eq s.peer v.peer,compare_eq s.endpoint v.endpoint]

theorem matched_eq {slots : Nat → Slot} {u : RequestMatch.Query}
    (row : ∀ j < 32, Agrees (slots j) (i.requests j)) (args : Matches u (needle i)) :
    RequestMatch.reference slots u = matched i := by
  have go (j n : Nat) (bound : j+n ≤ 32) :
      search slots u j n = search i.requests (needle i) j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [search,search,qualifies_eq (row j (by omega)) args,ih (j+1) (by omega)]
  exact go 0 32 (by decide)

theorem matched_valid (ok : matched i = some j) :
    j < 32 ∧ (i.requests j).marker ≠ 0 ∧ (i.requests j).kind = 1 ∧
      (i.requests j).requestId = identifier i ∧ SameId (i.requests j).nodeId i.sender ∧
      SameId (i.requests j).endpoint i.source := by
  have go (s n : Nat) (eq : search i.requests (needle i) s n = some j) :
      j < s+n ∧ qualifies (needle i) (i.requests j) = true := by
    induction n generalizing s with
    | zero => simp [search] at eq
    | succ n ih =>
      rw [search] at eq
      split at eq
      · cases eq
        exact ⟨by omega,by assumption⟩
      · obtain ⟨lt,cond⟩ := ih (s+1) eq
        exact ⟨by omega,cond⟩
  obtain ⟨lt,hit⟩ := go 0 32 ok
  simp only [qualifies,needle,RequestMatch.idMatch,RequestMatch.endpointMatch,
    RequestMatch.comparedSize,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨used,tag⟩,id⟩,peer⟩,source⟩ := hit
  have kind := congrArg (fun v : Word => v.setWidth 8) tag
  exact ⟨lt,used,by simpa using kind,id,(Reference.byteEqual_eq_one_iff _ _ _).mp peer,
    (Reference.byteEqual_eq_one_iff _ _ _).mp source⟩

end Discv5.OnPong
