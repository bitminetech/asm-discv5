import ImportedProofs.Discv5HandleMessage.Scan
import ImportedProofs.Discv5OnNodes.Sources
import ImportedProofs.Discv5HandleMessage.Views

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open OnNodes (visitLayout Parsed Fields)
open NodesRecord (ListView WireBytes Descriptor prefixWidth)
open OnAddNode (observeBytes)

theorem observed (m : Memory) (p : Word) (n : Nat) :
    observeBytes m.read8 p n = readBytes m p n := by
  apply List.ext_getElem
  · simp [observeBytes,readBytes_length]
  · intro i _ hi
    rw [readBytes_length] at hi
    simpa only [observeBytes,List.getElem_map,List.getElem_range] using (get_read (m := m) p n i hi).symm

namespace Table
variable (h : Table l m rs body)
include h

theorem encoded_region (d : Descriptor u) {start stop : Nat}
    (ptr : d.inputSpan.base = l.scratch.base + 9408#64 + BitVec.ofNat 64 start)
    (wire : d.wire = body.extract start stop) (fit : stop ≤ body.size) (ordered : start ≤ stop) :
    WireBytes d m.read8 := by
  unfold WireBytes
  rw [ptr,wire,observed,ByteArray.size_extract,Nat.min_eq_left fit]
  have eq := slice h.encoded (offset := start) (len := stop-start) (by omega)
  rw [Nat.add_sub_of_le ordered] at eq
  exact eq

theorem descriptor (u : NodesRecord.Layout) (hj : j < rs.size)
    (item : u.descriptor = itemAt rs body j) (ptr : u.item.base = row l j)
    (message : u.message.base = l.scratch.base+9408#64) (room : u.messageSize = 1280)
    (valid : Geometry body rs j) :
    ∃ p : Parsed u, Fields p m := by
  have tag : m.read64 u.item.base = u.tag := by
    rw [ptr,h.kind hj,NodesRecord.Layout.tag,item,itemAt.eq_def,dif_pos hj]
    cases hk : (recordAt rs j).kind <;> simp [hk]
  cases kind : (recordAt rs j).kind with
  | bytes =>
    have bytes := item.trans (h.leaf hj kind).2
    refine ⟨⟨none,fun _ => ⟨_,bytes⟩⟩,tag,?_,?_,?_⟩ <;> intro d impossible <;> cases impossible
  | list =>
    obtain ⟨start,lo,hi,header,payload⟩ := valid kind
    let r := recordAt rs j
    let n := BitVec.ofNat 64 r.length
    have exactLen : n.toNat = r.length := by
      have bound := h.small
      dsimp [n,r]
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    let v : ListView (children rs body j) n :=
      ⟨body.extract start r.offset,body.extract r.offset (r.offset+r.length),payload,
        by rw [ByteArray.size_extract,Nat.min_eq_left hi,Nat.add_sub_cancel_left,exactLen],
        by rw [exactLen]; exact header⟩
    have hs : v.header.size = r.offset-start := by
      change (body.extract start r.offset).size = _
      rw [ByteArray.size_extract,Nat.min_eq_left (by dsimp [r]; omega)]
    let desc : Descriptor u :=
      ⟨children rs body j,item.trans (fields hj kind),n,r.offset,v,
       ⟨by rw [hs]; omega,by rw [room,exactLen]; have := h.small; dsimp [r]; omega⟩⟩
    refine ⟨⟨some desc,by intro e; cases e⟩,tag,?_,?_,?_⟩
    · intro d eq
      change some desc = some d at eq
      cases eq
      rw [ptr]
      exact Table.read (j := j) (m := m) (l := l) (offset := 16) (h.data hj).2.2.1
    · intro d eq _
      change some desc = some d at eq
      cases eq
      rw [ptr]
      exact Table.read (j := j) (m := m) (l := l) (offset := 8) (h.data hj).2.1
    · intro d eq _
      change some desc = some d at eq
      cases eq
      refine h.encoded_region desc (start := start) (stop := r.offset+r.length) ?_ ?_ hi (by dsimp [r]; omega)
      · change u.message.base + BitVec.ofNat 64 (r.offset-prefixWidth n) = _
        rw [message,← NodesRecord.prefix_exact n v.headerEq,hs,
          Nat.sub_sub_self (show start ≤ r.offset from lo)]
      · exact ENRDecode.wireIntervals_append lo (Nat.le_add_right _ _) hi

end Table
end Discv5.HandleMessage
