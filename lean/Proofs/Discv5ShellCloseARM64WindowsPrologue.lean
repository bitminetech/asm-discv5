import Proofs.Discv5ShellCloseARM64WindowsMemory
import Proofs.Discv5ShellNowARM64SystemPrologue

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.ARM64.MacOS (Writes)
open Discv5.ShellNow.ARM64.System (sitePC site_succ firstSave saved)
open Discv5.Bucket.ARM64 (savePair saveOrder savedBytes saved_length sp_aligned save_offset
  add_imm append_word_pair write64_bytes wordBytes)
open Discv5.Copy.ARM64 (writeBytes_append writeBytes_outside writeBytes_perm)

def saveBase (s : State) : Address := s.sp - 64

theorem savedFrameWrites (s : State) (n : Nat) (bounded : n ≤ 4) :
    Writes [frame s] s.mem (saved s n).mem := by
  have state : (saved s n).mem = s.mem.writeBytes (saveBase s) (savedBytes s n) := rfl
  rw [state]
  refine ⟨?_, fun a => writeBytes_perm _ _ a _, ?_⟩
  · intro a outside
    apply writeBytes_outside
    intro inside
    apply outside (frame s) (by simp)
    apply widenStack s (off := 0) (width := (savedBytes s n).length) (by rw [saved_length]; omega)
    rw [BitVec.add_zero]
    exact inside
  · intro a width read
    have step (m : Memory) (p : Address) (data : List (BitVec 8))
        (h : m.canRead a width = true) : (m.writeBytes p data).canRead a width = true := by
      induction data generalizing m p with
      | nil => exact h
      | cons b tail loop =>
        exact loop _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ h)
    exact step _ _ _ read

theorem savedWrites (s : State) (n : Nat) (bounded : n ≤ 4) :
    Writes (allowedWrites s) s.mem (saved s n).mem := by
  apply (savedFrameWrites s n bounded).widen
  intro region member a contained
  simp only [List.mem_singleton] at member
  subst region
  exact ⟨frame s, by simp [allowedWrites], contained⟩

theorem saveAligned {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context} {s : State}
    (entry : Entry targets c s) : (saveBase s).toNat % 16 = 0 := by
  unfold saveBase
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.sp.toNat; have := entry.enoughStack; omega)]
  change (s.sp.toNat - 64) % 16 = 0
  have sp := entry.stackAligned
  have limit := entry.enoughStack
  omega

private theorem saveWritable {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {s : State} {m : Memory} (entry : Entry targets c s)
    (perm : ∀ a, m.perm a = s.mem.perm a) (off : Nat) (fits : off + 8 ≤ 64) :
    m.canWrite (saveBase s + BitVec.ofNat 64 off) 8 = true := by
  exact stackWritable entry perm fits

private theorem saveInitial {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {replies : Replies} {s : State} (entry : Entry targets c s) :
    CertifiedReplay s targets replies s [observe s instructions[0]!] [] (firstSave s) := by
  have left : s.mem.canWrite (saveBase s) 8 = true := by
    simpa only [BitVec.add_zero] using saveWritable entry (fun _ => rfl) 0 (by decide)
  have right : s.mem.canWrite (saveBase s + 8) 8 = true :=
    saveWritable entry (fun _ => rfl) 8 (by decide)
  let site : Fin words.length := ⟨0, by decide⟩
  have native : (program s.pc).evalInst instructions[site.val]! s = firstSave s := by
    change (if !s.spAligned then _ else _) = _
    rw [sp_aligned entry.stackAligned]
    change (if !(s.mem.canWrite (s.sp + (-64#64)) 8 && s.mem.canWrite (s.sp + (-64#64) + 8) 8)
      then s.setStatus (.Exception "permission fault")
      else ((savePair s (s.sp + (-64#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-64#64))).advancePC) = _
    rw [← BitVec.sub_eq_add_neg, show s.sp - 64#64 = saveBase s from rfl, left, right]
    change ((savePair s (saveBase s) (.gpr 29) .lr).writeReg64 .sp (saveBase s)).advancePC = _
    unfold savePair firstSave
    rw [write64_bytes, write64_bytes]
    change ((s.setMem ((s.mem.writeBytes (saveBase s) (wordBytes (s.readReg64 (.gpr 29)))).writeBytes
      (saveBase s + BitVec.ofNat 64 (wordBytes (s.readReg64 (.gpr 29))).length)
      (wordBytes (s.readReg64 .lr)))).writeReg64 .sp (saveBase s)).advancePC = _
    rw [← writeBytes_append]
    rfl
  exact executeMain entry (.refl _ _) site (by simp [site, sitePC]) entry.live native

private theorem setFP {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {replies : Replies} {s : State} (entry : Entry targets c s) :
    CertifiedReplay s targets replies (firstSave s) [observe (firstSave s) instructions[1]!] [] (saved s 1) := by
  let site : Fin words.length := ⟨1, by decide⟩
  have native : (program s.pc).evalInst instructions[site.val]! (firstSave s) = saved s 1 := by
    change (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstSave s) = _
    have addition : (program s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (firstSave s) = _ :=
      add_imm s.pc (firstSave s) (.gpr 29) .sp 0
    rw [addition, show (firstSave s).readReg64 .sp = saveBase s from rfl]
    change ((firstSave s).writeReg64 (.gpr 29) (saveBase s + 0#64)).advancePC = _
    rw [BitVec.add_zero]
    change (((firstSave s).writeReg64 (.gpr 29) (saveBase s)).setPC (sitePC s.pc 1 + 4#64)) = _
    rw [site_succ]
    rfl
  exact executeMain (u := firstSave s) entry (savedWrites s 1 (by decide)) site rfl entry.live native

private theorem saveNext {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {replies : Replies} {s : State} (entry : Entry targets c s)
    (n : Nat) (low : 0 < n) (high : n < 4) :
    CertifiedReplay s targets replies (saved s n)
      [observe (saved s n) instructions[n+1]!] [] (saved s (n+1)) := by
  let site : Fin words.length := ⟨n+1, by change n+1 < 33; omega⟩
  have which : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have enc : instructions[site.val]! =
      .stp .W64 (saveOrder n).1 (saveOrder n).2 (.Offset .sp (BitVec.ofNat 64 (16*n))) := by
    rcases which with eq | eq | eq <;> simp only [site, eq] <;> rfl
  have values : (saved s n).readReg64 (saveOrder n).1 = s.readReg64 (saveOrder n).1 ∧
      (saved s n).readReg64 (saveOrder n).2 = s.readReg64 (saveOrder n).2 := by
    rcases which with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  have writes := savedWrites s n (by omega)
  have left : (saved s n).mem.canWrite (saveBase s + BitVec.ofNat 64 (16*n)) 8 = true :=
    saveWritable entry writes.2.1 (16*n) (by omega)
  have right : (saved s n).mem.canWrite (saveBase s + BitVec.ofNat 64 (16*n) + 8#64) 8 = true := by
    rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact saveWritable entry writes.2.1 (16*n+8) (by omega)
  have native : (program s.pc).evalInst instructions[site.val]! (saved s n) = saved s (n+1) := by
    rw [enc]
    have store : (program s.pc).evalInst
        (.stp .W64 (saveOrder n).1 (saveOrder n).2 (.Offset .sp (BitVec.ofNat 64 (16*n)))) (saved s n) =
        (savePair (saved s n) (saveBase s + BitVec.ofNat 64 (16*n)) (saveOrder n).1 (saveOrder n).2).advancePC :=
      save_offset s.pc (saved s n) _ _ _ (sp_aligned (saveAligned entry)) left right
    rw [store]
    unfold savePair
    rw [values.1, values.2]
    have merged := append_word_pair s.mem (saveBase s) (savedBytes s n)
      (s.readReg64 (saveOrder n).1) (s.readReg64 (saveOrder n).2)
    dsimp only at merged
    rw [saved_length] at merged
    change ((saved s n).setMem (((s.mem.writeBytes (saveBase s) (savedBytes s n)).write64
      (saveBase s + BitVec.ofNat 64 (16*n)) (s.readReg64 (saveOrder n).1)).write64
      (saveBase s + BitVec.ofNat 64 (16*n) + 8) (s.readReg64 (saveOrder n).2))).setPC
      (sitePC s.pc (n+1) + 4#64) = _
    rw [merged, site_succ]
    rfl
  exact executeMain entry writes site rfl entry.live native

def prologueTrace (s : State) : List Observation :=
  [observe s instructions[0]!, observe (firstSave s) instructions[1]!,
   observe (saved s 1) instructions[2]!, observe (saved s 2) instructions[3]!,
   observe (saved s 3) instructions[4]!]

theorem prologue {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {replies : Replies} {s : State} (entry : Entry targets c s) :
    CertifiedReplay s targets replies s (prologueTrace s) [] (saved s 4) := by
  have one := saveInitial (replies := replies) entry
  have two := setFP (replies := replies) entry
  have three := saveNext (replies := replies) entry 1 (by decide) (by decide)
  have four := saveNext (replies := replies) entry 2 (by decide) (by decide)
  have five := saveNext (replies := replies) entry 3 (by decide) (by decide)
  exact one.append (two.append (three.append (four.append five)))

end Discv5.ShellClose.ARM64.Windows
