import Proofs.Discv5OnAddNodeCapacity
import RlpReference.Layout

namespace Discv5.OnAddNode
open Discv5.Baseline

def extent (r : Region) : Crypto.Baseline.Region := ⟨r.base,r.size⟩

theorem apart {a b : Region} (dis : a.Disjoint b) : (extent a).Disjoint (extent b) :=
  fun p both => dis p both.1 both.2

structure DecoderRegions (l : Layout) : Prop where
  record : (extent l.record).Valid
  scratch : (extent l.decoder).Valid
  output : (extent l.output).Valid
  stack : (extent l.decoderStack).Valid
  room : l.target.decoderBytes ≤ l.childSP.toNat
  recordScratch : (extent l.record).Disjoint (extent l.decoder)
  recordOutput : (extent l.record).Disjoint (extent l.output)
  recordStack : (extent l.record).Disjoint (extent l.decoderStack)
  scratchOutput : (extent l.decoder).Disjoint (extent l.output)
  scratchStack : (extent l.decoder).Disjoint (extent l.decoderStack)
  outputStack : (extent l.output).Disjoint (extent l.decoderStack)

theorem decoder_regions {l : Layout} (v : l.Valid) : DecoderRegions l := by
  have stack := (Layout.stack_partition v).2.2.1
  obtain ⟨_,_,_,outRecord,outScratch,recScratch⟩ := Layout.workspace_separation v
  have input := Layout.record_inside v
  have out := Layout.output_inside v
  have scratch := Layout.decoder_inside v
  refine ⟨input.1,scratch.1,out.1,stack.1,?_,apart recScratch,apart (opposite outRecord),
    apart (input.apart stack v.workspaceStack),apart (opposite outScratch),
    apart (scratch.apart stack v.workspaceStack),apart (out.apart stack v.workspaceStack)⟩
  have room := v.stackRoom
  unfold Target.below at room
  rw [Layout.child_sp v]
  omega

theorem extract_octet (m : Octets) (start k : Nat) (hk : k < 8) :
    (word64 m start).extractLsb' (8*k) 8 = m (start+k) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  unfold word64
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le,Nat.reduceMul,Nat.reduceSub,BitVec.extractLsb'_eq_self]

theorem word_at {m : Bytes} {a : Address} {start n : Nat}
    (eq : word64 (fun i => m (a + BitVec.ofNat 64 i)) start = BitVec.ofNat 64 n) (lt : n < 2^64) :
    Rlp.Layout.WordAt m a start n := by
  refine ⟨lt,?_⟩
  intro i
  have lane := extract_octet (fun j => m (a + BitVec.ofNat 64 j)) start i.val i.isLt
  rw [eq] at lane
  apply lane.symm.trans
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,
    Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem byte_list {l : Layout} {m : Bytes} (v : l.Valid) (small : l.wire.size ≤ 300)
    (raw : RecordAt (recordView l m) l.wire) :
    Rlp.Layout.ByteListAt m (extent l.record) 24 l.wire := by
  refine ⟨⟨⟨(decoder_regions v).record,(Layout.aligned v).2.1,by change 8 ≤ 328; decide,
    word_at (start := 0) (n := 328) raw.capacity (by decide)⟩,by decide,by decide,?_,
    word_at (start := 8) (n := 24) raw.offset (by decide),
    word_at raw.count (by omega)⟩,?_⟩
  · change 24 + 1*l.wire.size ≤ 328
    omega
  · intro i
    have byte := raw.payload i.val (by rw [Array.length_toList]; exact i.isLt)
    rw [Array.getElem_toList] at byte
    exact byte

end Discv5.OnAddNode
