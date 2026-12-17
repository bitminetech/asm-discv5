import ImportedProofs.Discv5OnFindNode.Groups

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def Child (q : Query) (j : Nat) (x : Item) :=
  ∃ before after, operands q = some (before ++ x::after) ∧
    j = first q + 1 + childrenRecords before

def active (i : Input) (j : Nat) :=
  (i.table.slots j).marker = 1 ∧ (i.table.slots j).live ≠ 0

def distance (i : Input) (j : Nat) :=
  LogDistance.reference i.table.localId (i.table.slots j).id

inductive Local where
  | enter
  | present
  | kind
  | parse
  | inspect
  | decode
  | range
  | capacity (n : Nat)
  | probe (n : Nat)
  | compare (n : Nat)
  | advance
  | insert (n : Nat)
  | beginSelect
  | results
  | room
  | next (n : Nat)
  | self (n : Nat)
  | remote
  | slotRoom
  | marker (j : Nat)
  | live (j : Nat)
  | matchId
  | put (n : Nat)
  | step
  | done
  | leave

inductive Op where
  | body (part : Local)
  | field
  | item (j : Nat) (x : Item)
  | distance (j : Nat)
  | measure
  | send

inductive Phase where
  | entry
  | field
  | present
  | kind
  | parse
  | inspect (j : Nat) (ds : List Nat)
  | item (j : Nat) (ds : List Nat) (x : Item)
  | decode (j : Nat) (ds : List Nat) (x : Item)
  | range (j : Nat) (ds : List Nat) (v : Word)
  | capacity (j : Nat) (ds : List Nat) (v : Word)
  | probe (j : Nat) (ds : List Nat) (v : Word) (n : Nat)
  | compare (j : Nat) (ds : List Nat) (v : Word) (n : Nat)
  | advance (j : Nat) (ds : List Nat) (v : Word) (n : Nat)
  | insert (j : Nat) (ds : List Nat) (v : Word)
  | beginSelect (ds : List Nat)
  | results (ds : List Nat) (n : Nat) (ys : List Selector)
  | room (ds : List Nat) (n : Nat) (ys : List Selector)
  | next (ds : List Nat) (n : Nat) (ys : List Selector)
  | self (ds : List Nat) (n : Nat) (ys : List Selector)
  | remote (ds : List Nat) (n : Nat) (ys : List Selector) (d : Nat)
  | scan (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | marker (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | live (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | distance (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | matchId (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | put (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | step (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat)
  | done (ds : List Nat) (n : Nat) (ys : List Selector)
  | measure
  | send
  | leave
  | returned

inductive Edge (i : Input) : Phase → Op → Phase → Prop where
  | enter : Edge i .entry (.body .enter) .field
  | field : Edge i .field .field .present
  | absent (empty : i.query.children[1]? = none) :
      Edge i .present (.body .present) .leave
  | present (x : Item) (hit : i.query.children[1]? = some x) :
      Edge i .present (.body .present) .kind
  | wrong (b : ByteArray) (hit : i.query.children[1]? = some (.bytes b)) :
      Edge i .kind (.body .kind) .leave
  | list (xs : List Item) (hit : i.query.children[1]? = some (.list xs)) :
      Edge i .kind (.body .kind) .parse
  | parse (xs : List Item) (ok : operands i.query = some xs) :
      Edge i .parse (.body .parse) (.inspect (first i.query+1) [])
  | more (j : Nat) (ds : List Nat) (x : Item) (child : Child i.query j x) (lt : j < limit i.query) :
      Edge i (.inspect j ds) (.body .inspect) (.item j ds x)
  | item (j : Nat) (ds : List Nat) (x : Item) (child : Child i.query j x) :
      Edge i (.item j ds x) (.item j x) (.decode (j+subtreeRecords x) ds x)
  | invalid (j : Nat) (ds : List Nat) (x : Item) (bad : scalar x = none) (reject : selected i = none) :
      Edge i (.decode j ds x) (.body .decode) .leave
  | valid (j : Nat) (ds : List Nat) (x : Item) (v : Word) (ok : scalar x = some v) :
      Edge i (.decode j ds x) (.body .decode) (.range j ds v)
  | high (j : Nat) (ds : List Nat) (v : Word) (large : 256 < v.toNat) :
      Edge i (.range j ds v) (.body .range) (.inspect j ds)
  | low (j : Nat) (ds : List Nat) (v : Word) (small : v.toNat ≤ 256) :
      Edge i (.range j ds v) (.body .range) (.capacity j ds v)
  | full (j : Nat) (ds : List Nat) (v : Word) (filled : ds.length = 16) :
      Edge i (.capacity j ds v) (.body (.capacity ds.length)) (.inspect j ds)
  | space (j : Nat) (ds : List Nat) (v : Word) (room : ds.length < 16) :
      Edge i (.capacity j ds v) (.body (.capacity ds.length)) (.probe j ds v 0)
  | probe (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (lt : n < ds.length) :
      Edge i (.probe j ds v n) (.body (.probe n)) (.compare j ds v n)
  | endProbe (j : Nat) (ds : List Nat) (v : Word) :
      Edge i (.probe j ds v ds.length) (.body (.probe ds.length)) (.insert j ds v)
  | duplicate (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (same : ds[n]? = some v.toNat) :
      Edge i (.compare j ds v n) (.body (.compare n)) (.inspect j ds)
  | other (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (diff : ds[n]? ≠ some v.toNat) :
      Edge i (.compare j ds v n) (.body (.compare n)) (.advance j ds v n)
  | advance (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (lt : n < ds.length) :
      Edge i (.advance j ds v n) (.body .advance) (.probe j ds v (n+1))
  | insert (j : Nat) (ds : List Nat) (v : Word)
      (ok : Valid (ds ++ [v.toNat])) :
      Edge i (.insert j ds v) (.body (.insert ds.length)) (.inspect j (ds ++ [v.toNat]))
  | collected (ds : List Nat) (ok : accepted i.query = some ds) :
      Edge i (.inspect (limit i.query) ds) (.body .inspect) (.beginSelect ds)
  | beginSelect (ds : List Nat) :
      Edge i (.beginSelect ds) (.body .beginSelect) (.results ds 0 [])
  | exhausted (ds : List Nat) (ys : List Selector) (ok : selected i = some ys) :
      Edge i (.results ds ds.length ys) (.body .results) .measure
  | results (ds : List Nat) (n : Nat) (ys : List Selector) (lt : n < ds.length) :
      Edge i (.results ds n ys) (.body .results) (.room ds n ys)
  | filled (ds : List Nat) (n : Nat) (ys : List Selector) (size : ys.length = 16)
      (ok : selected i = some ys) :
      Edge i (.room ds n ys) (.body .room) .measure
  | room (ds : List Nat) (n : Nat) (ys : List Selector) (size : ys.length < 16) :
      Edge i (.room ds n ys) (.body .room) (.next ds n ys)
  | zero (ds : List Nat) (n : Nat) (ys : List Selector) (zero : ds[n]? = some 0) :
      Edge i (.next ds n ys) (.body (.next n)) (.self ds (n+1) ys)
  | positive (ds : List Nat) (n : Nat) (ys : List Selector) (d : Nat)
      (hit : ds[n]? = some d) (pos : d ≠ 0) :
      Edge i (.next ds n ys) (.body (.next n)) (.remote ds (n+1) ys d)
  | self (ds : List Nat) (n : Nat) (ys : List Selector) :
      Edge i (.self ds n ys) (.body (.self ys.length)) (.results ds n (ys ++ [.localRecord]))
  | remote (ds : List Nat) (n : Nat) (ys : List Selector) (d : Nat) :
      Edge i (.remote ds n ys d) (.body .remote) (.scan ds n ys d 0)
  | capped (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (full : ys.length = 16) :
      Edge i (.scan ds n ys d j) (.body .slotRoom) (.results ds n ys)
  | scan (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (room : ys.length < 16) :
      Edge i (.scan ds n ys d j) (.body .slotRoom) (.marker ds n ys d j)
  | skip (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (bad : (i.table.slots j).marker ≠ 1) :
      Edge i (.marker ds n ys d j) (.body (.marker j)) (.step ds n ys d j)
  | member (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (ok : (i.table.slots j).marker = 1) :
      Edge i (.marker ds n ys d j) (.body (.marker j)) (.live ds n ys d j)
  | stale (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (bad : (i.table.slots j).live = 0) :
      Edge i (.live ds n ys d j) (.body (.live j)) (.step ds n ys d j)
  | live (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (ok : (i.table.slots j).live ≠ 0) :
      Edge i (.live ds n ys d j) (.body (.live j)) (.distance ds n ys d j)
  | distance (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) :
      Edge i (.distance ds n ys d j) (.distance j) (.matchId ds n ys d j)
  | mismatch (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (diff : distance i j ≠ d) :
      Edge i (.matchId ds n ys d j) (.body .matchId) (.step ds n ys d j)
  | matchId (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (same : distance i j = d) :
      Edge i (.matchId ds n ys d j) (.body .matchId) (.put ds n ys d j)
  | put (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) :
      Edge i (.put ds n ys d j) (.body (.put ys.length)) (.step ds n (ys ++ [.member j]) d j)
  | step (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (more : j+1 < 442) :
      Edge i (.step ds n ys d j) (.body .step) (.scan ds n ys d (j+1))
  | last (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) (last : j+1 = 442) :
      Edge i (.step ds n ys d j) (.body .step) (.done ds n ys)
  | done (ds : List Nat) (n : Nat) (ys : List Selector) :
      Edge i (.done ds n ys) (.body .done) (.results ds n ys)
  | measure : Edge i .measure .measure .send
  | send : Edge i .send .send .leave
  | leave : Edge i .leave (.body .leave) .returned

end Discv5.OnFindNode
