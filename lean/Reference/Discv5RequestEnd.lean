import Reference.Discv5LookupAdvance
import Reference.Discv5NodeFind
import Reference.Discv5NodeRemove

namespace Discv5.RequestEnd
open LookupAdvance (Word)

abbrev Byte := BitVec 8
abbrev Store := Reference.NodeRemove.Store

structure Peer where
  marker : Byte
  identifier : Nat → Byte
  live : Byte
  failures : Byte
  bucket : Byte
  added : Word

def Peer.slot (p : Peer) : NodeFind.Slot := ⟨p.marker,p.identifier⟩

def Peer.routing (p : Peer) : Reference.NodeCount.Slot :=
  ⟨p.marker,p.bucket,p.added⟩

structure Input where
  request : Word
  purpose : Byte
  success : Word
  id : Nat → Byte
  now : Word
  nodes : Word
  peers : Nat → Peer
  lookupBase : Word
  lookup : LookupAdvance.Input

def checked (i : Input) (j : Nat) : List Store :=
  let q := Reference.NodeRemove.slotAddress i.nodes j
  let p := i.peers j
  .byte (q+108) 0 ::
    if i.success ≠ 0 then [.byte (q+106) 1, .byte (q+107) 0]
    else
      let failures := p.failures.toNat + 1
      .byte (q+107) (BitVec.ofNat 8 failures) :: .word (q+128) i.now ::
        if p.live = 0 ∨ 3 ≤ failures then
          Reference.NodeRemove.stores (fun k => (i.peers k).routing) i.nodes j i.now
        else []

def candidate (i : Input) :=
  Reference.CandidateFind.find i.id
    (fun j => match i.lookup.candidates[j]? with
      | some c => LookupAdvance.targetByte c.peer.id
      | none => fun _ => 0)
    i.lookup.candidates.length

def answer (i : Input) : Word := if i.success = 0 then 3 else 2

def mark (state : Word) : Nat → List CandidateInsert.Candidate → List CandidateInsert.Candidate
  | _, [] => []
  | 0, c :: cs => {c with state} :: cs
  | j+1, c :: cs => c :: mark state j cs

def updated (i : Input) (j : Nat) : LookupAdvance.Input :=
  {i.lookup with candidates := mark (answer i) j i.lookup.candidates}

structure Result where
  writes : List Store
  advance : Option LookupAdvance.Input

def follow (i : Input) : Result :=
  if i.purpose = 2 then
    ⟨((NodeFind.reference (fun j => (i.peers j).slot) i.id).map (checked i)).getD [],none⟩
  else if i.purpose = 1 ∧ i.lookup.active ≠ 0 then
    match candidate i with
    | none => ⟨[],some i.lookup⟩
    | some j => ⟨[.word (Reference.CandidateFind.slotAddress i.lookupBase j + 104)
        (answer i)],some (updated i j)⟩
  else ⟨[],none⟩

/-- The caller frees the completed request before dispatching by purpose.
    The input to the optional advance includes that newly free slot. -/
def reference (i : Input) : Result :=
  let result := follow i
  {result with writes := .byte (i.request+124) 0 :: result.writes}

end Discv5.RequestEnd
