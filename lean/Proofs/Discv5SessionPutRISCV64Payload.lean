import Proofs.Discv5SessionPutRISCV64Tail
import Proofs.Discv5IPLANRISCV64Paths

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind.RISCV64 (request endpointBytes)

def HasWord (p : Placement) (s u : Machine) (off : Nat) (word : Address) : Prop :=
  ∀ i < 8, (view p u).byteAt (SelectedAddress p s + BitVec.ofNat 64 (off + i)) = scalarByte word i

theorem WordWritten.word {p : Placement} {s u v : Machine} {off : Nat} {word : Address}
    (out : WordWritten p s u v off word) : HasWord p s v off word := by
  intro i hi
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact out.bytes i hi

theorem WordWritten.keepWord {p : Placement} {s u v : Machine} {off previous : Nat} {word value : Address}
    (out : WordWritten p s u v off word) (old : HasWord p s u previous value) (endBound : previous + 8 ≤ 112)
    (apart : previous + 8 ≤ off ∨ off + 8 ≤ previous) : HasWord p s v previous value := by
  intro i hi
  exact (out.prev (previous + i) (by omega) (by omega)).trans (old i hi)

theorem scalar_word_byte (mapping : LinuxMapping) (addr : Address) (i : Nat) (fit : i < 8) :
    scalarByte (mappedBytes mapping addr 8) i = mapping.byteAt (addr + BitVec.ofNat 64 i) := by
  rw [← Discv5.IPLAN.RISCV64.mapped_octet mapping addr i fit]
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  simp [scalarByte, BitVec.getLsbD_ushiftRight, bound]

theorem key_word_byte (p : Placement) (s : Machine) (isRead upper : Bool) (i : Nat) (fit : i < 8) :
    scalarByte (keyWord p s isRead upper) i =
    (view p s).byteAt (keyBase s isRead + BitVec.ofNat 64 ((if upper then 8 else 0) + i)) := by
  unfold keyWord
  rw [scalar_word_byte _ _ i fit]
  cases upper
  · simp only [Bool.false_eq_true, if_false, BitVec.add_zero, Nat.zero_add]
  · change (view p s).byteAt (keyBase s isRead + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) =
      (view p s).byteAt (keyBase s isRead + BitVec.ofNat 64 (8 + i))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

structure PayloadWritten (p : Placement) (s : Machine) (base : Address) (u : Machine) : Prop where
  cursor : Cursor p s base 57 u
  context : WriteContext p s base u
  bytes : ∀ i < 112, (view p u).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) =
    payloadByte (resultPayload p s) i

private theorem payload_from_layout {p : Placement} {s t : Machine}
    (identifier : ∀ i < 32, (view p t).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) = request p s i)
    (endpoint : ∀ i < 32, (view p t).byteAt (SelectedAddress p s + BitVec.ofNat 64 (32 + i)) = endpointBytes p s i)
    (mark : HasWord p s t 64 (saturatedMarker (clockValue p s)))
    (wlow : HasWord p s t 72 (keyWord p s false false))
    (whigh : HasWord p s t 80 (keyWord p s false true))
    (rlow : HasWord p s t 88 (keyWord p s true false))
    (rhigh : HasWord p s t 96 (keyWord p s true true))
    (cnt : HasWord p s t 104 0) :
    ∀ i < 112, (view p t).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) = payloadByte (resultPayload p s) i := by
  intro i fit
  unfold payloadByte resultPayload inserted
  split
  · next h => exact identifier i h
  split
  · next h =>
    have arith : 32 + (i - 32) = i := by omega
    simpa only [arith] using endpoint (i - 32) (by omega)
  split
  · next h =>
    have arith : 64 + (i - 64) = i := by omega
    simpa only [arith] using mark (i - 64) (by omega)
  split
  · next h =>
    by_cases low : i < 80
    · have arith : 72 + (i - 72) = i := by omega
      have byte := (wlow (i - 72) (by omega)).trans (key_word_byte p s false false (i - 72) (by omega))
      simpa only [arith, keyBase, Bool.false_eq_true, if_false, Nat.zero_add] using byte
    · have arith : 80 + (i - 80) = i := by omega
      have index : 8 + (i - 80) = i - 72 := by omega
      have byte := (whigh (i - 80) (by omega)).trans (key_word_byte p s false true (i - 80) (by omega))
      simpa only [arith, keyBase, Bool.false_eq_true, if_false, if_true, index] using byte
  split
  · next h =>
    by_cases low : i < 96
    · have arith : 88 + (i - 88) = i := by omega
      have byte := (rlow (i - 88) (by omega)).trans (key_word_byte p s true false (i - 88) (by omega))
      simpa only [arith, keyBase, Bool.false_eq_true, if_false, if_true, Nat.zero_add] using byte
    · have arith : 96 + (i - 96) = i := by omega
      have index : 8 + (i - 96) = i - 88 := by omega
      have byte := (rhigh (i - 96) (by omega)).trans (key_word_byte p s true true (i - 96) (by omega))
      simpa only [arith, keyBase, if_true, index] using byte
  · have arith : 104 + (i - 104) = i := by omega
    simpa only [arith] using cnt (i - 104) (by omega)

def payloadTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  keyTrace p s base 43 44 false false ++ keyTrace p s base 45 46 false true ++
    keyTrace p s base 47 48 true false ++ keyTrace p s base 49 50 true true ++
    [event base 51 (wordOutput p s 104)] ++ markerWriteTrace p s base

theorem write_payload {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (copied : InputsCopied p s base u) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 14 ∧ GrantedTrace p s base trace ∧ trace = payloadTrace p s base ∧ PayloadWritten p s base v := by
  obtain ⟨a, ta, pa, ca, ga, ea, ia, xa, wa⟩ :=
    write_key_word (j := 44) (k := 45) entry copied.cursor copied.context false false rfl rfl rfl rfl
  obtain ⟨b, tb, pb, cb, gb, eb, ib, xb, wb⟩ :=
    write_key_word (j := 46) (k := 47) entry ia xa false true rfl rfl rfl rfl
  obtain ⟨c, tc, pc, cc, gc, ec, ic, xc, wc⟩ :=
    write_key_word (j := 48) (k := 49) entry ib xb true false rfl rfl rfl rfl
  obtain ⟨d, td, pd, cd, gd, ed, id, xd, wd⟩ :=
    write_key_word (j := 50) (k := 51) entry ic xc true true rfl rfl rfl rfl
  obtain ⟨e, te, pe, ce, ge, ee, ie, xe, we⟩ := write_counter entry id xd
  obtain ⟨v, tv, pv, cv, gv, ev, iv, xv, wv⟩ := write_marker entry ie xe
  have copiedPrefix (i : Nat) (fit : i < 64) :
      (view p v).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) =
        (view p u).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) := by
    have va := wa.prev i (by omega) (.inl (by change i < 72; omega))
    have vb := wb.prev i (by omega) (.inl (by change i < 80; omega))
    have vc := wc.prev i (by omega) (.inl (by change i < 88; omega))
    have vd := wd.prev i (by omega) (.inl (by change i < 96; omega))
    have ve := we.prev i (by omega) (.inl (by omega))
    have vv := wv.prev i (by omega) (.inl fit)
    exact vv.trans (ve.trans (vd.trans (vc.trans (vb.trans va))))
  have identifier : ∀ i < 32, (view p v).byteAt (SelectedAddress p s + BitVec.ofNat 64 i) = request p s i := by
    intro i fit
    have source := copied.bytes false i fit
    rw [copy_out_eq] at source
    exact (copiedPrefix i (by omega)).trans
      (by simpa only [copyOffset, Bool.false_eq_true, if_false, Nat.zero_add] using source)
  have endpoint : ∀ i < 32, (view p v).byteAt (SelectedAddress p s + BitVec.ofNat 64 (32 + i)) =
      endpointBytes p s i := by
    intro i fit
    have source := copied.bytes true i fit
    rw [copy_out_eq] at source
    exact (copiedPrefix (32 + i) (by omega)).trans source
  have word72 := wv.keepWord (we.keepWord (wd.keepWord (wc.keepWord (wb.keepWord wa.word
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)
  have word80 := wv.keepWord (we.keepWord (wd.keepWord (wc.keepWord wb.word (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  have word88 := wv.keepWord (we.keepWord (wd.keepWord wc.word (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)
  have word96 := wv.keepWord (we.keepWord wd.word (by decide) (by decide)) (by decide) (by decide)
  have word104 := wv.keepWord we.word (by decide) (by decide)
  refine ⟨v, _, pa.append (pb.append (pc.append (pd.append (pe.append pv)))), ?_, ga.append (gb.append (gc.append (gd.append (ge.append gv)))), ?_, iv, xv,
    payload_from_layout identifier endpoint wv.word word72 word80 word88 word96 word104⟩
  · simp only [List.length_append]
    omega
  · simp only [payloadTrace, ea, eb, ec, ed, ee, ev, List.append_assoc]

end Discv5.SessionPut.RISCV64
