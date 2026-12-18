import Proofs.Discv5DeriveKeysX86_64OuterTail

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode release_step releaseFrame returnSlots popInstruction)

theorem accesses_append (first last : List Instr) (s : Cpu) :
    accesses (first ++ last) s = accesses first s ++ accesses last (execute first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons i ops ih =>
    rw [List.cons_append, accesses, accesses, ih]
    rfl

private theorem enter_access {s t : Cpu} (p : Public s t) (ls : s.ms = none) (lt : t.ms = none) :
    accesses (callerEnter 760 7) s = accesses (callerEnter 760 7) t := by
  simp only [callerEnter, saveSlots, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    accesses]
  simp (config := {decide := true}) [step_push_reg, Live, ls, lt, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Regs.get_set_same, p.stack]

theorem front_public (layout : LinkLayout) (p : Public s t) (ls : s.ms = none) (lt : t.ms = none) :
    front layout s = front layout t := by
  have l := entry_effect s ls
  have r := entry_effect t lt
  unfold front
  congr 1
  · apply accesses_public (entry_supported layout) p.pc l.live r.live
    have L := entered_caller_state s 760 7
    have R := entered_caller_state t 760 7
    rw [entry, accesses_append, accesses_append, enter_access p ls lt,
      caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt,
      args_accesses _ (L.1.trans ls), args_accesses _ (R.1.trans lt)]
    simp only [L.2.2.1, R.2.2.1, Regs.get_set_same, Crypto.Poly1305.X86_64.callerStack, p.stack]
  · change Entered s (opening s) at l
    change Entered t (opening t) at r
    rw [callTrace, callTrace, l.pc, r.pc, l.stack, r.stack, p.pc, p.frame]

theorem leave_public (layout : LinkLayout) (p : Public s t) (l : ReadyToLeave s u)
    (r : ReadyToLeave t v) (left : Completed s (execute leave u))
    (right : Completed t (execute leave v)) : parentTrace leave u = parentTrace leave v := by
  apply accesses_public (leave_checked layout) (by rw [l.pc, r.pc, p.pc]) left.live right.live
  simp only [leave, returnCode, returnSlots, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, accesses, release_step _ _ _ l.live, release_step _ _ _ r.live, popInstruction]
  simp (config := {decide := true}) [step_pop_reg, Live, releaseFrame, l.live, r.live,
    localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Regs.get_set_same, Regs.get_set_ne, l.stack, r.stack, p.frame]

theorem dispatch_public (layout : LinkLayout) (b : Setup) (p : Public s t) (l : Active s u)
    (r : Active t v) (pc : u.rip = v.rip) : dispatchTrace layout b u = dispatchTrace layout b v := by
  have L := b.effect u l.live
  have R := b.effect v r.live
  unfold dispatchTrace
  congr 1
  · apply accesses_public (b.checked layout) pc L.live R.live
    cases b <;> simp only [Setup.code, salt_accesses _ l.live, salt_accesses _ r.live,
      extract_accesses _ l.live, extract_accesses _ r.live, label_accesses _ l.live,
      label_accesses _ r.live, ids_accesses _ l.live, ids_accesses _ r.live,
      expand_accesses _ l.live, expand_accesses _ r.live, l.stack, r.stack, p.frame]
  · rw [callTrace, callTrace, L.pc, R.pc, L.stack, R.stack, pc, l.stack, r.stack, p.frame]

theorem branch_public (p : Public s t) (l : AfterECDH s u) (r : AfterECDH t v) :
    parentTrace statusBranch u = parentTrace statusBranch v := by
  change [(u.rip, testStatus, []), ((step testStatus u).rip, jumpInvalid, [])] =
    [(v.rip, testStatus, []), ((step testStatus v).rip, jumpInvalid, [])]
  rw [test_effect u l.live, test_effect v r.live]
  simp only [afterTest, l.pc, r.pc, p.pc]

end Discv5.DeriveKeys.X86_64
