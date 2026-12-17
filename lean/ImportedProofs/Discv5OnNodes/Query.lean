import ImportedProofs.Discv5OnPong.Match

namespace Discv5.OnNodes
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure Slot where
  purpose : BitVec 8
  index : BitVec 8
  seen : BitVec 8
  total : BitVec 8

structure Input where
  query : Query
  id : List UInt8
  sender : Nat → BitVec 8
  source : Nat → BitVec 8
  requests : Nat → RequestMatch.Slot
  detail : Nat → Slot
  active : Nat → Word
  now : Word

def identifier (i : Input) := BitVec.ofNat 64 (LoadBE.reference i.id)
def needle (i : Input) : RequestMatch.Query := ⟨3,identifier i,i.sender,i.source⟩
def matched (i : Input) := RequestMatch.reference i.requests (needle i)

def entries (a : Query) : Option (List Item) := do
  let .list xs ← a.children[2]? | none
  some xs

structure Packet where
  count : Word
  records : List Item
  request : Nat

def accept (i : Input) : Option Packet := do
  if i.id.length ≠ 8 then none else
    let total ← number i.query 1
    let records ← entries i.query
    let j ← matched i
    some ⟨total,records,j⟩

def selectLookup (slot : Slot) (active : Nat → Word) : Option Nat :=
  if slot.purpose = 1 ∧ active slot.index.toNat ≠ 0 then some slot.index.toNat else none

def limit (slot : Slot) (reported : Word) :=
  if slot.total = 0 then max 1 (min reported.toNat 5) else slot.total.toNat

/-- The comparison uses the full increment. The byte store may wrap. -/
structure Receipt where
  seen : BitVec 8
  total : BitVec 8
  extend : Option Word

def receipt (slot : Slot) (reported now : Word) : Receipt :=
  let n := slot.seen.toNat + 1
  let threshold := limit slot reported
  ⟨BitVec.ofNat 8 n,BitVec.ofNat 8 threshold,if n < threshold then some (now+1000) else none⟩

structure Visit where
  index : Nat
  item : Item

def visits (pos : Nat) : List Item → List Visit
  | [] => []
  | x :: xs => ⟨pos,x⟩ :: visits (pos + subtreeRecords x) xs

structure Plan where
  request : Nat
  lookup : Option Nat
  records : List Visit
  result : Receipt

/-- Each immediate child is passed to nodes_record once, in wire order.
    A missing extension means request_end receives a successful response. -/
def reference (i : Input) : Option Plan := do
  let packet ← accept i
  let slot := i.detail packet.request
  some ⟨packet.request,selectLookup slot i.active,visits (first i.query 2 + 1) packet.records,
    receipt slot packet.count i.now⟩

open RequestMatch (qualifies search)
variable {i : Input} {j : Nat}

theorem matched_eq {slots : Nat → RequestMatch.Slot} {u : RequestMatch.Query}
    (row : ∀ j < 32, Agrees (slots j) (i.requests j)) (args : Matches u (needle i)) :
    RequestMatch.reference slots u = matched i := by
  have go (j n : Nat) (bound : j+n ≤ 32) :
      search slots u j n = search i.requests (needle i) j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [search,search,OnPong.qualifies_eq (row j (by omega)) args,ih (j+1) (by omega)]
  exact go 0 32 (by decide)

theorem matched_valid (ok : matched i = some j) :
    j < 32 ∧ (i.requests j).marker ≠ 0 ∧ (i.requests j).kind = 3 ∧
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

end Discv5.OnNodes
