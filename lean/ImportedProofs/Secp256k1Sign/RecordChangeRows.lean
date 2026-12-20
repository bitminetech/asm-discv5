import ImportedProofs.Secp256k1Sign.RecordChangeStaging

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.EntrySet (Entry)
open AES128GHASH.RV64 (octets)
open Arm64 (Memory)

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

def field (read : ReadByte) (a : Address) (n : Nat) :=
  (List.range n).map (fun j => UInt8.ofBitVec (read (a + BitVec.ofNat 64 j)))

def row (read : ReadByte) (a : Address) : Entry :=
  ⟨field read (a+8) (read a).toNat,field read (a+24) (read (a+1)).toNat⟩

def Rows (read : ReadByte) (base : Address) (xs : List Entry) :=
  ∀ i (hi : i < xs.length), row read (location base i) = xs[i]

variable {base : Address} {read : ReadByte} {xs : List Entry} {f : Nat → Entry}
    {x : Input} {ws : List Entry} {m : Memory} {sk : Vector UInt8 32}

theorem rows (asRow : ∀ i, f i = row read (location base i))
    (eq : (List.range xs.length).map f = xs) : Rows read base xs := by
  intro i hi
  have h := congrArg (fun ys => ys[i]?) eq
  dsimp only at h
  rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_map,List.getElem_range,
    List.getElem?_eq_getElem hi,asRow] at h
  exact Option.some.inj h

theorem rows_enr (asRow : ∀ i, f i = row read (location base i))
    (eq : ((List.range xs.length).map f).map Entry.enrPair = xs.map Entry.enrPair) :
    Rows read base xs := by
  apply rows asRow
  exact List.map_injective_iff.mpr SetEndpoint.enrPair_injective eq

theorem field_eq {a : Address} {i n : Nat} (addr : a = base + BitVec.ofNat 64 i)
    (fit : 504 ≤ i) (endPos : i+n ≤ 2040)
    (same : ∀ j, 496 ≤ j → j < 2040 → window read base j = stateAt m base j) :
    field read a n = octets m a n := by
  unfold field octets
  apply List.map_congr_left
  intro j mem
  have hj := List.mem_range.mp mem
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact congrArg UInt8.ofBitVec (same (i+j) (by omega) (by omega))

theorem Rows.table_slot (old : Rows read base xs) (valid : Input.Valid ⟨0,xs⟩)
    (same : ∀ j, 496 ≤ j → j < 2040 → window read base j = stateAt m base j)
    (i : Nat) (hi : i < xs.length) : TableSlot m (location base i) xs[i] := by
  have small : xs.length ≤ 16 := valid.1
  obtain ⟨_,key,value⟩ := valid.2 xs[i] (List.getElem_mem hi)
  change xs[i].key.length ≤ 16 at key
  change xs[i].value.length ≤ 64 at value
  have bounds : 504 ≤ slot i ∧ slot i + 96 ≤ 2040 := by
    unfold slot EntrySet.entriesOffset EntrySet.slotSize
    omega
  have shape := old i hi
  have k := congrArg Entry.key shape
  have v := congrArg Entry.value shape
  simp only [row] at k v
  have lenK := congrArg List.length k
  have lenV := congrArg List.length v
  simp only [field,List.length_map,List.length_range] at lenK lenV
  have head : read (location base i) = m.read8 (location base i) := same _ (by omega) (by omega)
  have second : read (location base i + 1) = m.read8 (location base i + 1) := by
    simpa only [location,window,stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using
      same (slot i + 1) (by omega) (by omega)
  refine ⟨head ▸ lenK,second ▸ lenV,?_,?_⟩
  · rw [lenK] at k
    have addr : location base i + 8 = base + BitVec.ofNat 64 (slot i + 8) := by
      rw [location,BitVec.ofNat_add,← BitVec.add_assoc];rfl
    rw [← field_eq addr (by omega) (by omega) same]
    exact k
  · rw [lenV] at v
    have addr : location base i + 24 = base + BitVec.ofNat 64 (slot i + 24) := by
      rw [location,BitVec.ofNat_add,← BitVec.add_assoc];rfl
    rw [← field_eq addr (by omega) (by omega) same]
    exact v

open Discv5.Bucket.ARM64 (packed_wordBytes)

theorem encoded_count (w : Address)
    (encoded : ∀ j < 8, stateAt m base (496+j) = Action.littleByte w j) :
    m.read64 (base + 496) = w := by
  have b (i : Fin 8) : m.read8 (base + 496 + BitVec.ofNat 64 i.val) =
      w.extractLsb' (8*i.val) 8 := by
    simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using encoded i i.isLt
  unfold Arm64.Memory.read64
  rw [b ⟨0,by decide⟩, b ⟨1,by decide⟩, b ⟨2,by decide⟩, b ⟨3,by decide⟩,
      b ⟨4,by decide⟩, b ⟨5,by decide⟩, b ⟨6,by decide⟩, b ⟨7,by decide⟩]
  exact packed_wordBytes _

/-- The setter supplies the active entries. Its frame and the sequence store
    keep the original key, including across the native return-address store. -/
theorem Staged.to_input {source : ReadByte} {status : Option Address}
    (h : Staged x ws (window source base) (window read base) status)
    (ordered : Ordered x) (valid : ∀ e ∈ ws, e.Valid)
    (secret : field source base 32 = sk.toList)
    (written : Rows read base (next x ws).entries)
    (incremented : Same (stateAt m base) (writeSeq (x.seq+1) (window read base))) :
    StateInput m base (next x ws) sk := by
  obtain ⟨count,post,encoded,frame⟩ := h
  have ok := (table_preserved ordered valid).1
  have same (j : Nat) (lo : 496 ≤ j) (hi : j < 2040) :
      window read base j = stateAt m base j := by
    rw [incremented j (by omega),writeSeq,if_neg (by omega)]
  refine ⟨ok,?_,(sequence_written incremented).word,?_,written.table_slot ok same⟩
  · rw [← secret]
    unfold field octets
    apply List.map_congr_left
    intro j mem
    have hj := List.mem_range.mp mem
    apply congrArg UInt8.ofBitVec
    change stateAt m base j = window source base j
    rw [incremented j (by omega),writeSeq,if_neg (by omega),frame j (by omega) (by omega)]
  · have len := encoded_count (m := m) (base := base) count (fun j hj =>
      (same (496+j) (by omega) (by omega)).symm.trans (encoded j hj))
    have small : (next x ws).entries.length ≤ 16 := ok.1
    rw [len,post.size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Discv5.RecordBuild.Change
