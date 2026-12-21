import ImportedProofs.Secp256k1Sign.InitTable

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open SetEndpoint (RawTable rawStep rawUpdate)
open RecordBuild.Change (Same slots StateBytes tableByte full next singleton)
open Discv5.Baseline (Address)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul

def firstTable := rawUpdate [] (fun _ _ => 0) [idEntry]
def secondTable (d : Fn) := rawUpdate [idEntry] firstTable.bytes [publicEntry d]

theorem fold_table (c : Config) (d : Fn) (wire : ByteArray) :
    (start c d wire).table c =
      rawUpdate [idEntry,publicEntry d] (secondTable d).bytes c.writes := by
  change rawUpdate [] (fun _ _ => 0) (idEntry :: publicEntry d :: c.writes) = _
  simp only [firstTable,secondTable,rawUpdate,List.foldl_cons,List.foldl_nil,
    rawStep,insert_id,insert_public]
  rfl

def Blank (s fields : StateBytes) :=
  Same s fields ∧ ∀ i, 496 ≤ i → i < 2040 → s i = 0

variable {s t u v fields : StateBytes} {c : Config} {d : Fn} {wire : ByteArray}
  {ra rb re na nb ne : Address}

theorem Blank.initial (h : Blank s fields) : SameSlots (slots s) (fun _ _ => 0) := by
  intro i hi j hj
  rw [slots,h.2 _ (by omega) (by omega)]
  rfl

theorem first_stage (h : Blank s fields) (call : Update [] [idEntry] s t ra na) :
    ra = 0 ∧ na = 1 ∧ Same t (tableByte fields firstTable) ∧
      SameSlots (slots t) firstTable.bytes ∧
      ∀ i < 2096, i < 496 ∨ 2040 ≤ i → t i = fields i := by
  refine ⟨?_,?_,call.apply h.initial (fun i hi _ => h.1 i hi)⟩
  · exact Option.some.inj call.setter.code
  · exact call.setter.size

theorem second_stage (h : Blank s fields) (left : Update [] [idEntry] s t ra na)
    (right : Update [idEntry] [publicEntry d] t u rb nb) :
    rb = 0 ∧ nb = 2 ∧ Same u (tableByte fields (secondTable d)) ∧
      SameSlots (slots u) (secondTable d).bytes ∧
      ∀ i < 2096, i < 496 ∨ 2040 ≤ i → u i = fields i := by
  obtain ⟨_,_,_,same,keep⟩ := first_stage h left
  refine ⟨?_,?_,right.apply same keep⟩
  · have rc := right.setter.code
    simp only [full,singleton,insert_public] at rc
    exact Option.some.inj rc
  · have n := right.setter.size
    simp only [next,singleton,insert_public,List.length_cons,List.length_nil] at n
    exact n

theorem staged (ok : c.scalar = some d) (h : Blank s (start c d wire).fields)
    (left : Update [] [idEntry] s t ra na) (right : Update [idEntry] [publicEntry d] t u rb nb)
    (endpoint : Update [idEntry,publicEntry d] c.writes u v re ne) :
    ra = 0 ∧ rb = 0 ∧ re = 0 ∧ ne = BitVec.ofNat 64 (c.record d).entries.length ∧
      Same v ((start c d wire).staged c) := by
  obtain ⟨rc,_,_,same,keep⟩ := second_stage h left right
  refine ⟨(first_stage h left).1,rc,?_,endpoint.setter.size,?_⟩
  · have r := endpoint.setter.code
    have fits : full ⟨0,[idEntry,publicEntry d]⟩ c.writes = false := (room ok).1
    rw [fits] at r
    exact Option.some.inj r
  · rw [Node.staged,fold_table]
    exact (endpoint.apply same keep).1

end Discv5.Init
