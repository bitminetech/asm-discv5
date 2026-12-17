import ImportedProofs.Discv5SendMessage.X86_64Exit
import ImportedProofs.Discv5SendMessage.Protected
import Proofs.Discv5SendMessageX86_64Route

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open PacketEncode (SameBytes)
open Discv5.Bucket.X86_64 (read_write_word read_word_unchanged writeN_outside)
open Discv5.NodeAdd.X86_64 (continuation)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {l : Layout} {i : Input} {s : Cpu} {code : Address → Prop} {m : Mem}
set_option maxRecDepth 14000
set_option maxHeartbeats 370000

def spillsArea (l : Layout) : Crypto.Baseline.Region := ⟨l.sp - 72#64,16⟩

theorem spills_inside (v : l.Valid i) (a : l.isa = .x86_64) :
    Within (spillsArea l) l.stack ∧ (spillsArea l).Disjoint l.savedArea := by
  have room : l.own = 72 := by rw [Layout.own,a]
  have save : l.saveDepth = 48 := by rw [Layout.saveDepth,a]
  have size := (Layout.adjustment l).1
  have lower := v.stackRoom
  have width := l.sp.isLt
  have saved := Layout.saved_start v
  have begin : l.stack.base.toNat = l.sp.toNat - l.depth := Layout.stack_start v (Nat.le_refl _)
  have area : (spillsArea l).base.toNat = l.sp.toNat - 72 :=
    Layout.stack_start (n := 72) v (by omega)
  have len : (spillsArea l).bytes = 16 := rfl
  have full : l.stack.bytes = l.depth + l.linkBytes := rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold Crypto.Baseline.Region.Valid
    omega
  · intro q h
    unfold Crypto.Baseline.Region.Contains at *
    omega
  · intro q h
    unfold Crypto.Baseline.Region.Contains at *
    omega

theorem child_link (v : l.Valid i) (a : l.isa = .x86_64) :
    Layout.WordIn l.frame.stack l.childSP := by
  have size : l.frame.stack.bytes = l.frame.depth + 8 := by
    change l.frame.depth + l.linkBytes = _
    unfold Layout.linkBytes
    rw [a]
    rfl
  have low : l.frame.stack.base + BitVec.ofNat 64 l.frame.depth = l.childSP :=
    BitVec.sub_add_cancel _ _
  have word := Layout.word_offset (off := l.frame.depth) (Layout.frame_valid v).stack_valid size.symm.le
  rw [low] at word
  exact word

theorem child_sp (a : l.isa = .x86_64) :
    (spillsArea l).base - 8 = l.childSP := by
  change l.sp - 72#64 - 8#64 = _
  rw [BitVec.sub_sub]
  unfold Layout.childSP Layout.own Layout.linkBytes
  rw [a]
  rfl

theorem push_frame (v : l.Valid i) (a : l.isa = .x86_64) (addr : Address)
    (sp : s.regs.rsp = (spillsArea l).base) :
    let t := s.push .q addr
    t.regs.rsp = l.childSP ∧ continuation t = addr ∧
    Changes (scope l code).protected (byteView s.mem) (byteView t.mem) l.frame.stack.Contains := by
  have eq := (congrArg (fun r => r-8) sp).trans (child_sp a)
  refine ⟨eq,read_write_word _ _ _,?_⟩
  have wr := word_effect (held := (scope l code).protected) s.mem (s.regs.rsp-8) addr
  exact wr.footprint (by rw [eq]; exact child_link v a)

def spilledPair (sp key msg : Address) (m : Mem) :=
  (m.writeSize .q sp key).writeSize .q (sp+8) msg

structure PairAt (l : Layout) (m : Mem) (key msg : Address) : Prop where
  first : m.readSize .q (spillsArea l).base = key
  second : m.readSize .q ((spillsArea l).base+8) = msg

private theorem first_word (m : Mem) (sp key msg : Address) :
    (spilledPair sp key msg m).readSize .q sp = key := by
  have keep : ((m.writeSize .q sp key).writeSize .q (sp+8) msg).readSize .q sp =
      (m.writeSize .q sp key).readSize .q sp := by
    apply read_word_unchanged
    intro j hj
    exact writeN_outside (m.writeSize .q sp key) (sp+8) (sp+BitVec.ofNat 64 j) msg 8 (by
      intro k hk eq
      rw [BitVec.add_assoc] at eq
      have cancel := (BitVec.add_right_inj sp).mp eq
      have nat := congrArg BitVec.toNat cancel
      change (BitVec.ofNat 64 j).toNat = (8#64 + BitVec.ofNat 64 k).toNat at nat
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at nat
      omega)
  exact keep.trans (read_write_word m sp key)

theorem pair_frame (v : l.Valid i) (a : l.isa = .x86_64) (sep : CodeSeparate l code)
    (key msg : Address) :
    let n := spilledPair (spillsArea l).base key msg m
    PairAt l n key msg ∧ DataSame l (byteView m) (byteView n) ∧
      Preserved l code (byteView m) (byteView n) := by
  let sp := (spillsArea l).base
  obtain ⟨sub,disjoint⟩ := spills_inside v a
  have first := word_effect (held := (scope l code).protected) m sp key
  have second := word_effect (held := (scope l code).protected) (m.writeSize .q sp key) (sp+8) msg
  have lo : Layout.WordIn (spillsArea l) sp :=
    fun j h => caller_region_contains_offset _ sub.1 j (by change j < 16; omega)
  have hi : Layout.WordIn (spillsArea l) (sp+8) :=
    Layout.word_offset (off := 8) sub.1 (Nat.le_refl _)
  have frame := (first.footprint lo).trans (second.footprint hi)
  have keep := Layout.saved_stack v
  exact ⟨⟨first_word m sp key msg,read_write_word (m.writeSize .q sp key) (sp+8) msg⟩,stack_keeps v (frame.widen sub.2),
    frame.agree keep.1 (fun q h => .inr (.inl (keep.2 q h))) (fun q h w => disjoint q ⟨w,h⟩),
    fun q h => frame q (.inl h) (fun w => sep.text q h |>.1 (sub.2 q w)),
    fun q h => frame q (.inr (.inr (.inr (.inl h.1)))) (fun w => v.stackScratch q ⟨sub.2 q w,h.1⟩)⟩

end Discv5.SendMessage.X86_64
