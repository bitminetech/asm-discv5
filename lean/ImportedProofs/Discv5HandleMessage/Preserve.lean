import ImportedProofs.Discv5HandleMessage.Store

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

open Zero.ARM64 (Within)
open Bucket.ARM64 (write64_outside)
open Copy.ARM64 (readBytes_outside)
variable {n : Memory} {id : ByteArray} {q : Word}

/-- Only the body and the item table are live after selecting a field.
    A callee can change its stack and the dispatcher can fill the ID slot. -/
structure Preserved (l : Layout) (m n : Memory) : Prop where
  body : ∀ j < 1280, n.read8 (l.scratch.base + BitVec.ofNat 64 (9408+j)) =
    m.read8 (l.scratch.base + BitVec.ofNat 64 (9408+j))
  items : ∀ j < 40984, n.read8 ((OnPong.itemsArea l).base + BitVec.ofNat 64 j) =
    m.read8 ((OnPong.itemsArea l).base + BitVec.ofNat 64 j)

theorem Preserved.word (same : Preserved l m n) {value : Nat} (bound : j+8 ≤ 40984)
    (old : WordAt m.read8 (OnPong.itemsArea l).base j value) :
    WordAt n.read8 (OnPong.itemsArea l).base j value :=
  ⟨old.1,fun k => (same.items _ (by omega)).trans (old.2 k)⟩

theorem Table.keep (h : Table l m rs body) (same : Preserved l m n) :
    Table l n rs body := by
  refine ⟨h.small,h.well,?_,fun i => (same.body _ (by have := h.small; omega)).trans (h.encoded i)⟩
  obtain ⟨⟨⟨valid,aligned,size,cap⟩,low,even,fit,offset,count⟩,records⟩ := h.output
  refine ⟨⟨⟨valid,aligned,size,same.word (by decide) cap⟩,low,even,fit,
    same.word (by decide) offset,same.word (by decide) count⟩,?_⟩
  intro i
  have limit := h.capacity
  obtain ⟨a,b,c,d⟩ := records i
  exact ⟨same.word (by omega) a,same.word (by omega) b,same.word (by omega) c,same.word (by omega) d⟩

theorem preserved_of_frame
    (frame : ∀ q, ¬ Within (l.scratch.base+64) 16 q → n.read8 q = m.read8 q) :
    Preserved l m n := by
  constructor
  · intro k hk
    apply frame
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact apart (p := l.scratch.base) (a := 9408) (b := 64) (n := 1280) (k := 16)
      (by decide) (by decide) (by decide) _ ⟨k,hk,rfl⟩
  · intro k hk
    apply frame
    exact apart (p := l.scratch.base) (a := 23776) (b := 64) (n := 40984) (k := 16)
      (by decide) (by decide) (by decide) _ ⟨k,hk,rfl⟩

theorem Table.after_store (h : Table l m rs body) (small : id.size ≤ 8) :
    Table l (store l m id) rs body :=
  h.keep (preserved_of_frame fun _ outside => store_outside small outside)

theorem cleared_source (data : Identifier l m q body id) (bound : body.size ≤ 1279) :
    readBytes (clear l m id.size) (OnPong.addr l m q) id.size = nativeBytes id := by
  have extent := data.extent
  have inBody (u : Word) (hit : Within (OnPong.addr l m q) id.size u) :
      Within (l.scratch.base+9408) 1280 u := by
    obtain ⟨j,hj,rfl⟩ := hit
    refine ⟨(OnPong.start m q).toNat+j,by omega,?_⟩
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc]
    rfl
  have lo := apart (p := l.scratch.base) (a := 9408) (b := 64) (n := 1280) (k := 8)
    (by decide) (by decide) (by decide)
  have hi := apart (p := l.scratch.base) (a := 9408) (b := 72) (n := 1280) (k := 8)
    (by decide) (by decide) (by decide)
  unfold clear
  rw [Bucket.ARM64.write64_bytes,Bucket.ARM64.write64_bytes,
    readBytes_outside _ _ _ _ _ (fun u hit => lo u (inBody u hit)),
    readBytes_outside _ _ _ _ _ (fun u hit => hi u (inBody u hit)),data.data]

theorem store_copy (data : Identifier l m q body id) (bound : body.size ≤ 1279) :
    (clear l m id.size).writeBytes (l.scratch.base+64)
      (readBytes (clear l m id.size) (OnPong.addr l m q) id.size) = store l m id := by
  rw [cleared_source data bound]; rfl

theorem store_padding (l : Layout) (m : Memory) (id : ByteArray) (unused : id.size ≤ j)
    (inside : j < 8) :
    (store l m id).read8 (l.scratch.base+64+BitVec.ofNat 64 j) = 0#8 := by
  have out : ¬ Within (l.scratch.base+64) (nativeBytes id).length
      (l.scratch.base+64+BitVec.ofNat 64 j) := by
    rw [native_size]
    rintro ⟨k,hk,eq⟩
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at same
    omega
  have bytes : readBytes (clear l m id.size) (l.scratch.base+64) 8 =
      Bucket.ARM64.wordBytes 0 := by
    rw [clear,Bucket.ARM64.write64_bytes]
    exact Copy.ARM64.read_written _ _ _ (by change 8 ≤ 2^64; decide)
  have atByte := get_read (m := clear l m id.size) (l.scratch.base+64) 8 j inside
  have zero : (clear l m id.size).read8 (l.scratch.base+64+BitVec.ofNat 64 j) = 0#8 := by
    rw [← atByte]
    simp only [bytes]
    have : ∀ k : Fin 8, (Bucket.ARM64.wordBytes 0)[k.val]'k.isLt = 0#8 := by decide
    exact this ⟨j,inside⟩
  unfold store Memory.read8
  rw [Copy.ARM64.writeBytes_outside _ _ _ _ out]
  exact zero

end Discv5.HandleMessage
