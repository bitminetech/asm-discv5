import ImportedProofs.Secp256k1Verify.RISCV64.LiftReturn
import ImportedProofs.Secp256k1Verify.RISCV64.Exit

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.P256.ModPow.RISCV64 (Readable read_word_of_agreement run)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Readable.replay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound)

theorem Entry.lift_return_outside {s t : CPU} (h : Entry s) (result : LiftReturned s t)
    (p : Addr) (away : ¬ (stack s).Contains p) : t.mem.cells p = s.mem.cells p := by
  apply Eq.trans _ (h.lift_outside p away)
  apply result.frame p
  · rw [child_stack]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1936; decide) p hit)
  · rw [child_output]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1936; decide) p hit)

theorem Entry.lift_return_saved {s t : CPU} (h : Entry s) (result : LiftReturned s t) (i : Fin 13) :
    t.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have read := Readable.slice h.stackRead 1824 104 (by decide) (by decide : 1824 + 104 ≤ 1936)
  have agrees (p : Addr) (hit : (saveArea s).Contains p) : t.mem.cells p = (entered s).mem.cells p := by
    rw [← (lift_entry s).memory]
    apply result.frame p
    · rw [child_stack]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨inside, hit⟩
    · rw [child_output]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ h.stackRead.extent
        (by decide) (by change _ ≤ 1936; decide) p ⟨inside, hit⟩
  have word := read_word_of_agreement (entered s).mem t.mem (saveArea s) read.extent agrees
    (8 * i.val) (by change _ ≤ 104; have := i.isLt; omega)
  rw [save_base] at word
  exact word.trans ((enter_effect s).saved i)

theorem Entry.return_grants {s t : CPU} {events : List (List Access)} (h : Entry s)
    (path : Replay (images s.pc) s events t) (sp : t.reg 2 = s.reg 2 - 944#64) :
    DataGrants leaveFrame t := by
  apply leave_data
  intro slot member
  have saved := Readable.slice (Readable.replay h.stackRead path) 1824 104 (by decide)
    (by decide : 1824 + 104 ≤ 1936)
  have indices : frameSlots.all (fun f => decide (f.index < 13)) = true := by decide +kernel
  have index := of_decide_eq_true (List.all_eq_true.mp indices slot member)
  have address : t.reg 2 + BitVec.ofNat 64 (832 + 8 * slot.index) =
      (saveArea s).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [sp, save_base, savedBase, BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact saved.window _ (by omega) (by change _ ≤ 104; omega)

structure Rejected (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = 5#64
  frame : ∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p

def RejectedTrace (s : CPU) (events : List (List Access)) : Prop :=
  ∃ t trace, LiftReturned s t ∧ LiftTrace s t trace ∧ t.reg 10 = 5#64 ∧
    events = (trace ++ observations [reject] t) ++ observations leaveFrame (reject.step t)

set_option maxRecDepth 16000 in
theorem Entry.rejected_call {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x750#64) r).base
      (Secp256k1LiftX.RISCV64.fetchRegion (s.pc + 0x750#64) r).bytes = true)
    (invalid : liftX (inputTag s) (inputX s) = none) :
    ∃ out events, Replay (images s.pc) s events out ∧ Rejected s out ∧ events.length ≤ stepBound + 39 ∧ RejectedTrace s events := by
  obtain ⟨t, firstEvents, first, closed, count, observed⟩ := h.lift_return table fetch
  let body := reject.step t
  obtain ⟨pc, regs, memory⟩ := reject_effect t
  have status : t.reg 10 = 5#64 := by rw [closed.status, invalid]; rfl
  have atExit : body.pc = s.pc + BitVec.ofNat 64 0x714 := by
    rw [show body.pc = _ from pc, status, if_neg (by decide : (5#64 : Addr) ≠ 0#64), closed.pc, BitVec.add_assoc]
    rfl
  have stackBody : body.reg 2 = s.reg 2 - 944#64 :=
    (congrArg (fun registers => (CPU.mk 0 registers t.mem).reg 2) regs).trans closed.sp
  have branch : Replay (images s.pc) t (observations [reject] t) body :=
    wrapper_replay (wrapper_paths s.pc).2.2.1 closed.pc (first.keeps_code h.loaded)
      (first.keeps_exec (h.executable .verify)) (by constructor <;> trivial)
  have through := first.append branch
  have exit := wrapper_replay (wrapper_paths s.pc).2.2.2 atExit (through.keeps_code h.loaded)
    (through.keeps_exec (h.executable .verify)) (h.return_grants through stackBody)
  have regsOut := leave_effect s body stackBody h.linkEven (fun i => by
    rw [show body.mem = _ from memory]
    exact h.lift_return_saved closed i)
  refine ⟨run leaveFrame body, (firstEvents ++ observations [reject] t) ++ observations leaveFrame body,
    through.append exit, ⟨regsOut.pc, regsOut.stack, regsOut.restored, ?_, ?_⟩, ?_, ⟨t, firstEvents, closed, observed, status, rfl⟩⟩
  · exact regsOut.result.trans
      ((congrArg (fun registers => (CPU.mk 0 registers t.mem).reg 10) regs).trans status)
  · intro p away
    rw [regsOut.memory, show body.mem = _ from memory]
    exact h.lift_return_outside closed p away
  · rw [List.length_append, List.length_append]
    change firstEvents.length + 1 + 15 ≤ stepBound + 39
    omega

end Discv5.Imported.Secp256k1Verify.RISCV64
