import ImportedProofs.Discv5HandleMessage.Plain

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
open Copy.ARM64 (readBytes_outside read_written writeBytes_outside)
open Bucket.ARM64 (write64_bytes write64_outside)
open SendMessage (offset_aligned offsets_apart)

variable {p : Word} {a b value : Nat} {d : SendMessage.Input}
  {plaintext : ByteArray} {offset : Nat} {tag : UInt8}

def encodedArea (l : Layout) := Layout.atOffset l.scratch 9384 1304

/-- The body copy starts after all three ByteList header stores. -/
def stage (l : Layout) (m : Memory) (n : Nat) : Memory :=
  let p := (encodedArea l).base
  let t := m.write64 (p+16#64) (BitVec.ofNat 64 n)
  (t.write64 p 1304).write64 (p+8#64) 24

def copied (l : Layout) (m : Memory) (body : ByteArray) : Memory :=
  (stage l m body.size).writeBytes ((encodedArea l).base+24#64) (nativeBytes body)

def staged (l : Layout) (m : Memory) (body : ByteArray) : Memory :=
  (copied l m body).write64 (OnPong.itemsArea l).base 40984

theorem keep_word {n : Memory} (atWord : WordAt m.read8 p a value)
    (same : ∀ i < 8, n.read8 (p + BitVec.ofNat 64 (a+i)) = m.read8 (p + BitVec.ofNat 64 (a+i))) :
    WordAt n.read8 p a value := ⟨atWord.1,fun i => (same i i.isLt).trans (atWord.2 i)⟩

theorem word_after {w : Word} (atWord : WordAt m.read8 p a value)
    (left : a+8 ≤ 2^64) (right : b+8 ≤ 2^64) (sep : a+8 ≤ b ∨ b+8 ≤ a) :
    WordAt (m.write64 (p+BitVec.ofNat 64 b) w).read8 p a value := by
  apply keep_word atWord
  intro i hi
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  unfold Memory.read8
  rw [write64_outside _ _ _ _ (apart left right sep _ ⟨i,hi,rfl⟩)]

theorem start_word (m : Memory) (p : Word) (n : Nat) (bound : n < 2^64) :
    WordAt (m.write64 p (BitVec.ofNat 64 n)).read8 p 0 n := by
  simpa using write_word_at m p 0 n bound

theorem staged_header (l : Layout) (m : Memory) {n : Nat} (small : n ≤ 1279) :
    let s := stage l m n
    let p := (encodedArea l).base
    WordAt s.read8 p 0 1304 ∧ WordAt s.read8 p 8 24 ∧ WordAt s.read8 p 16 n := by
  dsimp only [stage]
  let p := (encodedArea l).base
  refine ⟨word_after (b := 8) (start_word _ _ 1304 (by decide)) (by decide) (by decide) (by decide),
    write_word_at _ _ _ _ (by decide),?_⟩
  have len := write_word_at m p 16 n (by omega)
  have keep := word_after (b := 0) (w := 1304) len (by decide) (by decide) (by decide)
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at keep
  exact word_after (b := 8) keep (by decide) (by decide) (by decide)

theorem staged_source (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList) :
    readBytes (stage l m body.size) (inputStart l offset + 1#64) body.size = nativeBytes body := by
  obtain ⟨_,bytes,len⟩ := h.unpack split
  have fit := h.bounds
  have inside (u : Word) (hit : Within (inputStart l offset + 1#64) body.size u) :
      Within l.plaintext.base 1304 u := by
    obtain ⟨j,hj,rfl⟩ := hit
    refine ⟨offset+1+j,by omega,?_⟩
    rw [BitVec.ofNat_add,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc]
    rfl
  have outside (u : Word) (hit : Within (inputStart l offset + 1#64) body.size u)
      (k : Nat) (hk : k ≤ 16) :
      ¬ Within ((encodedArea l).base + BitVec.ofNat 64 k) 8 u := by
    intro bad
    obtain ⟨j,hj,rfl⟩ := bad
    apply apart (p := l.scratch.base) (a := 5472) (b := 9384) (n := 1304) (k := 24)
      (by decide) (by decide) (by decide) _ (inside _ hit)
    exact ⟨k+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩
  have zero (u : Word) (hit : Within (inputStart l offset + 1#64) body.size u) :
      ¬ Within (encodedArea l).base 8 u := by simpa using outside u hit 0 (by decide)
  dsimp only [stage]
  rw [write64_bytes,write64_bytes,write64_bytes,
    readBytes_outside _ _ _ _ _ (fun u hu => outside u hu 8 (by decide)),
    readBytes_outside _ _ _ _ _ zero,
    readBytes_outside _ _ _ _ _ (fun u hu => outside u hu 16 (by decide)),bytes]

end Discv5.HandleMessage
