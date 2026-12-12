import Proofs.Discv5ShellCloseARM64WindowsPreserved
import Proofs.Discv5ShellNowARM64SystemEpilogue

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.ARM64.MacOS (Writes)
open Discv5.Copy.ARM64 (canRead_split)
open Discv5.ShellNow.ARM64.System (saveMem stack saved_values sitePC site_succ popPair popFinal returned)
open Discv5.Bucket.ARM64 (loadPair load_offset saveOrder slot_second sp_aligned slot)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 7500
set_option maxHeartbeats 2600000

structure Restoring (s u : State) : Prop where
  writes : Writes (allowedWrites s) s.mem u.mem
  saved : ∀ off < 64, u.mem.cells (saveBase s + BitVec.ofNat 64 off) =
    (saveMem s).cells (saveBase s + BitVec.ofNat 64 off)
  sp : u.sp = saveBase s
  running : u.status = .Running
  preserved : Preserved s u

private theorem savedWord {s u : State} (rest : Restoring s u) (off : Nat) (fits : off + 8 ≤ 64) :
    u.mem.read64 (saveBase s + BitVec.ofNat 64 off) = (saveMem s).read64 (saveBase s + BitVec.ofNat 64 off) := by
  apply read64_same
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rest.saved (off+i) (by omega)

private theorem restRead {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u) (off : Nat) (fits : off + 8 ≤ 64) :
    u.mem.canRead (u.sp + BitVec.ofNat 64 off) 8 = true := by
  rw [rest.sp]
  have grant := entry.frameReadable
  change s.mem.canRead (saveBase s) 64 = true at grant
  rw [show 64 = off + (8 + (64 - (off + 8))) by omega, canRead_split, canRead_split] at grant
  exact rest.writes.2.2 _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1

private theorem keeps_popping {s u : State} (rest : Restoring s u) {k : Nat} (lo : 0 < k) (hi : k < 4) :
    Restoring s (popPair s u k) := by
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases casesK with rfl | rfl | rfl <;>
    exact ⟨rest.writes, rest.saved, rest.sp, rest.running, rest.preserved.pop _ (by decide) (by decide)⟩

private theorem restore_pair {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u) (k : Nat) (bound : k < 4) :
    (program s.pc).evalInst (.ldp .W64 false (saveOrder k).1 (saveOrder k).2
        (.Offset .sp (BitVec.ofNat 64 (16*k)))) u = popPair s u k := by
  have align : u.spAligned = true := sp_aligned (by rw [rest.sp]; exact saveAligned entry)
  have left := restRead entry rest (16*k) (by omega)
  have right : u.mem.canRead (u.sp + BitVec.ofNat 64 (16*k) + 8) 8 = true := by
    rw [BitVec.add_assoc, show (8 : Address) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact restRead entry rest (16*k+8) (by omega)
  have exec : (program s.pc).evalInst (.ldp .W64 false (saveOrder k).1 (saveOrder k).2
      (.Offset .sp (BitVec.ofNat 64 (16*k)))) u =
      (loadPair u (u.sp + BitVec.ofNat 64 (16*k)) (saveOrder k).1 (saveOrder k).2).advancePC :=
    load_offset s.pc u _ _ _ align left right
  rw [exec]
  unfold loadPair popPair
  have a := savedWord rest (16*k) (by omega)
  have b := savedWord rest (16*k+8) (by omega)
  obtain ⟨x,y⟩ := saved_values s bound
  have addr : saveBase s + BitVec.ofNat 64 (16*k) = slot (stack s) (2*k) := by
    rw [slot, show 16*k = 8*(2*k) by omega]
    rfl
  have next : saveBase s + BitVec.ofNat 64 (16*k+8) = slot (stack s) (2*k+1) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, addr]
    exact slot_second _ _
  rw [rest.sp, BitVec.add_assoc, show (8 : Address) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
    a, b, addr, next, x, y]

private theorem restore_final {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {s u : State} (entry : Entry targets c s) (rest : Restoring s u) :
    (program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64)) u = popFinal s u := by
  have align : u.spAligned = true := sp_aligned (by rw [rest.sp]; exact saveAligned entry)
  have left : u.mem.canRead u.sp 8 = true := by simpa only [BitVec.add_zero] using restRead entry rest 0 (by decide)
  have right : u.mem.canRead (u.sp + 8) 8 = true := restRead entry rest 8 (by decide)
  change (if !u.spAligned then _ else _) = _
  rw [align]
  change (if !(u.mem.canRead u.sp 8 && u.mem.canRead (u.sp + 8) 8)
    then u.setStatus (.Exception "permission fault")
    else ((loadPair (u.writeReg64 .sp (u.sp + 64)) u.sp (.gpr 29) .lr).advancePC)) = _
  rw [left, right]
  change ((loadPair (u.writeReg64 .sp (u.sp + 64)) u.sp (.gpr 29) .lr).advancePC) = _
  have restoredSP : u.sp + 64 = s.sp := by
    rw [rest.sp]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨a,b⟩ := saved_values s (k := 0) (by decide)
  have first : u.mem.read64 (saveBase s) = s.readReg64 (.gpr 29) := by
    have x : u.mem.read64 (saveBase s) = (saveMem s).read64 (saveBase s) := by
      simpa only [BitVec.add_zero] using savedWord rest 0 (by decide)
    exact x.trans (by simpa only [slot, Nat.mul_zero, BitVec.add_zero, saveOrder] using a)
  have second : u.mem.read64 (saveBase s + 8) = continuation s := (savedWord rest 8 (by decide)).trans b
  rw [restoredSP]
  unfold loadPair
  change (((u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (u.mem.read64 u.sp)).writeReg64 .lr
    (u.mem.read64 (u.sp + 8))).advancePC = _
  rw [rest.sp, first, second]
  rfl

def popThree (s u : State) : State := popPair s (popPair s (popPair s u 3) 2) 1

def exit (s u : State) : State := (popFinal s (popThree s u)).setPC (continuation s)

theorem restoreABI {s u : State} (ready : Restoring s u) : ABI s (exit s u) := by
  have r3 := ready.preserved.pop 3 (by decide) (by decide)
  have r2 := r3.pop 2 (by decide) (by decide)
  have r1 := r2.pop 1 (by decide) (by decide)
  have p : Preserved s (exit s u) := r1.finalPop.setPC _
  refine ⟨?_, p.vectors, p.thread, p.symbols⟩
  intro r low high
  by_cases kept : retained r
  · exact p.regs r kept
  · have saved : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
        r = 29#5 ∨ r = 30#5 := by
      simp only [retained] at kept
      bv_omega
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def restoreTrace (s u : State) : List Observation :=
  [observe u instructions[28]!,
   observe (popPair s u 3) instructions[29]!,
   observe (popPair s (popPair s u 3) 2) instructions[30]!,
   observe (popThree s u) instructions[31]!,
   observe (popFinal s (popThree s u)) instructions[32]!]

theorem restore {targets : ImportTargets} {c : Discv5.ShellClose.Windows.Context}
    {replies : Replies} {s u : State} (entry : Entry targets c s)
    (rest : Restoring s u) (pc : u.pc = sitePC s.pc 28) :
    CertifiedReplay s targets replies u (restoreTrace s u) [] (exit s u) := by
  let u1 := popPair s u 3
  let u2 := popPair s u1 2
  let u3 := popPair s u2 1
  let u4 := popFinal s u3
  have st1 : Restoring s u1 := keeps_popping rest (by decide) (by decide)
  have st2 : Restoring s u2 := keeps_popping st1 (by decide) (by decide)
  have st3 : Restoring s u3 := keeps_popping st2 (by decide) (by decide)
  have p1 : u1.pc = sitePC s.pc 29 := by change u.pc + 4#64 = _; rw [pc, site_succ]
  have p2 : u2.pc = sitePC s.pc 30 := by change u1.pc + 4#64 = _; rw [p1, site_succ]
  have p3 : u3.pc = sitePC s.pc 31 := by change u2.pc + 4#64 = _; rw [p2, site_succ]
  have p4 : u4.pc = sitePC s.pc 32 := by change u3.pc + 4#64 = _; rw [p3, site_succ]
  have pair0 : (program s.pc).evalInst instructions[28]! u = u1 := restore_pair entry rest 3 (by decide)
  have pair1 : (program s.pc).evalInst instructions[29]! u1 = u2 := restore_pair entry st1 2 (by decide)
  have pair2 : (program s.pc).evalInst instructions[30]! u2 = u3 := restore_pair entry st2 1 (by decide)
  have pair3 : (program s.pc).evalInst instructions[31]! u3 = u4 := restore_final entry st3
  have ret : (program s.pc).evalInst instructions[32]! u4 = exit s u := rfl
  have e0 := executeMain (replies := replies) entry rest.writes ⟨28,by decide⟩ pc rest.running pair0
  have e1 := executeMain (replies := replies) entry st1.writes ⟨29,by decide⟩ p1 st1.running pair1
  have e2 := executeMain (replies := replies) entry st2.writes ⟨30,by decide⟩ p2 st2.running pair2
  have e3 := executeMain (replies := replies) (u := u3) entry st3.writes ⟨31,by decide⟩ p3 st3.running pair3
  have e4 := executeMain (replies := replies) (u := u4) entry st3.writes ⟨32,by decide⟩ p4 st3.running ret
  exact e0.append (e1.append (e2.append (e3.append e4)))

end Discv5.ShellClose.ARM64.Windows
