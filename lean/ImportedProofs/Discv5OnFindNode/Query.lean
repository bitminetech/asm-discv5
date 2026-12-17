import Proofs.Discv5OnFindNodeCollect
import Proofs.Discv5ItemUIntEthLib
import Reference.Discv5MsgField
import ImportedProofs.Discv5NodesPack.Plan
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.OnFindNode
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress)
open NodesSend (Request Record)
open SendMessage (Word Layout)
open ShellSockaddr (UDPEndpoint)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure Query where
  offset : Word
  children : List Item

def describe : Item → ItemUInt.Item
  | .bytes b => ⟨1,BitVec.ofNat 64 (MsgFinish.nativeBytes b).length,MsgFinish.nativeBytes b⟩
  | .list _ => ⟨2,0,[]⟩

def operands (q : Query) : Option (List Item) :=
  match (q.children[1]? : Option Item) with
  | some (.list xs) => some xs
  | _ => none

def descriptors (q : Query) := (operands q).map (List.map describe)

def accepted (q : Query) := (descriptors q).bind (collect [])

def shape (q : Query) := Reference.MsgField.Layout.ofChildren q.children
def first (q : Query) := 1 + ((q.children.take 1).map subtreeRecords).sum
def limit (q : Query) := first q + 1 + childrenRecords ((operands q).getD [])

def header (l : Layout) : Word := l.scratch.base + 23776
def origin (l : Layout) (q : Query) := header l + q.offset
def field (l : Layout) (q : Query) :=
  Reference.MsgField.ethlibAddress (origin l q) (.list q.children) 1

def scalar (x : Item) := ItemUInt.ethlibReference (some (describe x))

def distances (l : Layout) (j : Nat) := l.scratch.base + 13280#64 + (BitVec.ofNat 64 j <<< 3)

def memberAt (l : Layout) (j : Nat) := l.state + 2096#64 + BitVec.ofNat 64 (448*j)

def selection (l : Layout) : Selector → Word
  | .localRecord => 0
  | .member j => memberAt l j

structure Input where
  query : Query
  table : Table
  id : NodesSend.Id
  source : UDPEndpoint
  record : Selector → Item
  encoding : Selector → ByteArray

def record (l : Layout) (i : Input) (x : Selector) : Record :=
  ⟨selection l x,i.record x,i.encoding x⟩

def selected (i : Input) := reference i.table (descriptors i.query)

def request (l : Layout) (i : Input) (total : Word) : Request :=
  ⟨i.id,i.source,0,total,((selected i).getD []).map (record l i)⟩

def measure (l : Layout) (i : Input) := request l i 0
def packets (l : Layout) (i : Input) := (NodesPack.reference (measure l i)).length
def response (l : Layout) (i : Input) := request l i (BitVec.ofNat 64 (packets l i))

def Recognized (i : Input) : Selector → Prop
  | .localRecord => True
  | .member j => j < 442 ∧ (i.table.slots j).marker = 1 ∧ (i.table.slots j).live ≠ 0

structure WellFormed (l : Layout) (i : Input) : Prop where
  id : i.id.length ≤ 8
  records : ∀ x, Recognized i x → (record l i x).Canonical
  bounded : ∀ xs, operands i.query = some xs → ∀ x ∈ xs, (describe x).payload.length ≤ 1280

theorem selected_eq (i : Input) :
    selected i = (accepted i.query).map (select i.table) := by
  unfold selected reference accepted
  cases descriptors i.query with
  | none => rfl
  | some xs =>
    change (collect [] xs).bind (fun ds => some (select i.table ds)) =
      (collect [] xs).map (select i.table)
    cases collect [] xs <;> rfl

theorem recognized (i : Input) {x : Selector} (inside : x ∈ (selected i).getD []) :
    Recognized i x := by
  rw [selected_eq] at inside
  cases h : accepted i.query with
  | none => simp [h] at inside
  | some ds =>
    simp only [h,Option.map_some,Option.getD_some] at inside
    cases x with
    | localRecord => trivial
    | member j =>
      have ok := member_valid _ inside
      exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

theorem selected_size (i : Input) : ((selected i).getD []).length ≤ 16 := by
  rw [selected_eq]
  cases accepted i.query with
  | none => exact Nat.zero_le _
  | some ds => exact select_size _ _

theorem ready {l : Layout} {i : Input} (ok : WellFormed l i) (total : Word) :
    NodesPack.Ready (request l i total) := by
  refine ⟨?_,ok.id,?_⟩
  · simpa [request,NodesSend.Request.stop] using selected_size i
  · intro x hx
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
    exact ok.records y (recognized i mem)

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

end Discv5.OnFindNode
