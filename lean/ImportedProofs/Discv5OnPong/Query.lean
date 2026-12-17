import ImportedProofs.Discv5RequestDispatch.Chain
import ImportedProofs.Discv5RequestStart.Plan
import Proofs.Discv5ItemUIntEthLib
import Reference.Discv5RequestMatch
import Reference.Discv5MsgField
import Reference.Discv5Action
import Reference.Discv5NodeFind
import Reference.Discv5RequestEnd

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure Query where
  offset : Word
  children : List Item

def describe : Item → ItemUInt.Item
  | .bytes b => ⟨1,BitVec.ofNat 64 (MsgFinish.nativeBytes b).length,MsgFinish.nativeBytes b⟩
  | .list _ => ⟨2,0,[]⟩

def shape (q : Query) := Reference.MsgField.Layout.ofChildren q.children
def header (l : Layout) : Word := l.scratch.base + 23776
def origin (l : Layout) (q : Query) := header l + q.offset
def first (q : Query) (k : Word) := 1 + ((q.children.take k.toNat).map subtreeRecords).sum
def field (l : Layout) (q : Query) (k : Word) :=
  Reference.MsgField.ethlibAddress (origin l q) (.list q.children) k

def scalar (x : Item) := ItemUInt.ethlibReference (some (describe x))
def number (q : Query) (k : Word) := q.children[k.toNat]?.bind scalar

def ip (q : Query) : Option (List (BitVec 8)) := do
  let .bytes b ← q.children[2]? | none
  let data := MsgFinish.nativeBytes b
  if data.length = 4 ∨ data.length = 16 then some data else none

structure Observation where
  bytes : List (BitVec 8)
  port : Word

def Observation.family (o : Observation) : Word := if o.bytes.length = 4 then 4 else 6

def observation (q : Query) : Option Observation := do
  let bytes ← ip q
  let port ← number q 3
  if port.toNat < 65536 then some ⟨bytes,port⟩ else none

structure Input where
  query : Query
  id : List UInt8
  sender : Nat → BitVec 8
  source : Nat → BitVec 8
  requests : Nat → RequestMatch.Slot
  peers : Nat → RequestEnd.Peer
  stored : Nat → Word

def Input.nodes (i : Input) (j : Nat) := (i.peers j).slot

def identifier (i : Input) := BitVec.ofNat 64 (LoadBE.reference i.id)
def needle (i : Input) : RequestMatch.Query := ⟨1,identifier i,i.sender,i.source⟩
def matched (i : Input) := RequestMatch.reference i.requests (needle i)

def accept (i : Input) : Option (Word × Nat) := do
  if i.id.length ≠ 8 then none else
    let seq ← number i.query 1
    let j ← matched i
    some (seq,j)

def publish (q : Query) (capacity used : Nat) : Option (Observation × Action.Reservation) := do
  let seen ← observation q
  let slot ← Action.reference capacity used 80 4
  some (seen,slot)

def refresh (i : Input) (seq : Word) (j : Nat) : Option Nat := do
  let n ← NodeFind.reference i.nodes (i.requests j).nodeId
  if (i.stored n).toNat < seq.toNat then some n else none

def ask (l : Layout) (n : Nat) : RequestStart.Args :=
  ⟨l.state+2096+BitVec.ofNat 64 (448*n),771,1,0⟩

structure Plan where
  request : Nat
  endpoint : Option (Observation × Action.Reservation)
  update : Option Nat

/-- The observation is optional. A missing endpoint or a full queue does
    not prevent retiring the matching request or checking its sequence. -/
def reference (i : Input) (capacity used : Nat) : Option Plan := do
  let (seq,j) ← accept i
  some ⟨j,publish i.query capacity used,refresh i seq j⟩

theorem scalar_eq {x : Item} (small : (describe x).payload.length ≤ 1280) :
    scalar x = ItemUInt.reference (some (describe x)) := by
  apply ItemUInt.ethlibReference_eq
  intro desc eq
  cases eq
  cases x with
  | list => rfl
  | bytes b =>
    change (MsgFinish.nativeBytes b).length ≤ 1280 at small
    change (MsgFinish.nativeBytes b).length = (BitVec.ofNat 64 (MsgFinish.nativeBytes b).length).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Discv5.OnPong
