import Proofs.Discv5NodesRecordStage
import Proofs.Discv5NodesRecordAction
import Proofs.Discv5OnAddNodeSnapshot
import Proofs.Discv5OnAddNodeReadback

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader observeBytes observe_succ word64 Published routed)

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem bytes_split (m : OnAddNode.Bytes) (a : Address) (n k : Nat) :
    observeBytes m a (n+k) =
      observeBytes m a n ++ observeBytes m (a + BitVec.ofNat 64 n) k := by
  induction n generalizing a with
  | zero => simp [observeBytes]
  | succ n ih =>
    rw [Nat.succ_add,observe_succ,observe_succ m a n,ih,List.cons_append,
      BitVec.add_assoc,Nat.add_comm n 1,BitVec.ofNat_add]

theorem observed_word (m : Reader) (a : Address) :
    observeBytes m.byte a 8 = (List.range 8).map (Action.littleByte (m.word a)) := by
  rw [m.little]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h
  all_goals
    rw [h]
    simp only [Action.littleByte,word64,Nat.zero_add,Nat.reduceMul]
    repeat first
    | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    | rw [BitVec.extractLsb'_eq_self]

theorem observed_endpoint (m : Reader) (a : Address) :
    observeBytes m.byte a 32 = endpointBytes (m.endpoint a) := by
  rw [bytes_split _ _ 24 8,bytes_split _ _ 16 8,bytes_split _ _ 8 8,
    observed_word,observed_word,observed_word,observed_word]
  simp only [endpointBytes,Reader.endpoint,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

variable {l : Layout} {m n : OnAddNode.Bytes} {r : ENRDecode.CheckedRecord}

theorem FieldWritten.byte {f : Field} (h : FieldWritten l f m n) (i : Nat) (hi : i < f.width) :
    n ((f.dest l).base + BitVec.ofNat 64 i) = m ((f.source l).base + BitVec.ofNat 64 i) := by
  unfold FieldWritten observeBytes at h
  have val := congrArg (fun xs : Bytes => xs[i]!) h
  dsimp only at val
  rw [getElem!_pos _ _ (by simpa), getElem!_pos _ _ (by simpa)] at val
  simpa only [List.getElem_map,List.getElem_range] using val

def DecodedAt (l : Layout) (m : OnAddNode.Bytes) (r : ENRDecode.CheckedRecord) : Prop :=
  Published (fun i => m (l.output.base + BitVec.ofNat 64 i)) r

theorem staged_id (source : DecodedAt l m r) (move : FieldWritten l .identifier m n) :
    Encodes (fun i => n (l.view.base + BitVec.ofNat 64 i)) (decodedId r) := by
  intro i hi
  have b := move.byte i hi
  rw [Field.id_dest,Field.id_source] at b
  exact b.trans (Published.id_byte source i hi)

theorem staged_key (source : DecodedAt l m r) (move : FieldWritten l .key m n)
    (size : r.publicKey.size = 33) :
    observeBytes n (l.view.base + 32#64) 33 = r.publicKey.data.toList.map UInt8.toBitVec := by
  have len : r.publicKey.data.toList.length = 33 := size
  apply List.ext_getElem
  · simp [observeBytes,len]
  intro i hi hj
  have fit : i < 33 := by simpa [observeBytes] using hi
  have b := move.byte i fit
  have k := source.key i (by omega)
  rw [Field.key_dest] at b
  change n _ = m (l.output.base + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) at b
  rw [BitVec.add_assoc l.output.base,← BitVec.ofNat_add] at b
  simp only [observeBytes,List.getElem_map,List.getElem_range]
  exact b.trans k

def peerAt (m : Reader) (a : Address) : CandidateInsert.Node :=
  ⟨m.node a, observeBytes m.byte (a+32#64) 72⟩

def padding (l : Layout) (m : Reader) : Bytes := observeBytes m.byte (l.view.base+65#64) 7

theorem padding_size (l : Layout) (m : Reader) : (padding l m).length = 7 := by
  simp [padding,observeBytes]

theorem staged_view (out : Reader) (wire : ByteArray) (size : r.publicKey.size = 33)
    (id : Encodes (fun i => out.byte (l.view.base + BitVec.ofNat 64 i)) (decodedId r))
    (key : observeBytes out.byte (l.view.base+32#64) 33 = r.publicKey.data.toList.map UInt8.toBitVec) :
    peerAt out l.view.base =
      privateView (routed wire r size) (out.endpoint l.endpointBuffer.base) (padding l out) := by
  have node : out.node l.view.base = decodedId r :=
    id_ext (fun i hi => (out.network _ i hi).trans (id i hi))
  unfold peerAt
  rw [node,bytes_split _ _ 40 32,bytes_split _ _ 33 7,observed_endpoint,key,
    BitVec.add_assoc,BitVec.add_assoc]
  rfl

end Discv5.NodesRecord
