import ImportedProofs.Secp256k1Verify.RISCV64.Replay
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Poly1305.RISCV64MacStart
import Proofs.P256ModPow.RISCVControl

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_mem frameSlot_index aligned_link)
open Crypto.Poly1305.RISCV64 (callerLeave execute caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress dataEvents dataEvents_append data_grants_of_events savedOffset)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def extend (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

private def reloadShort (slot : FrameSlot) : Crypto.Poly1305.RISCV64.Op :=
  Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2 (savedOffset 832 slot)) 2

private theorem suffix_width_independent (slots : List FrameSlot) (s t : CPU)
    (regs : s.regs = t.regs) (memory : s.mem = t.mem) :
    run (slots.map restore ++ [scalar (.addi 2 2 944#64) 4, scalar .ret 2]) s =
      execute (slots.map reloadShort ++ [Crypto.Poly1305.RISCV64.scalar (.addi 2 2 944#64) 2,
        Crypto.Poly1305.RISCV64.scalar .ret 2]) t := by
  induction slots generalizing s t with
  | nil =>
    cases s; cases t
    cases regs; cases memory
    rfl
  | cons slot tail ih =>
    change run (tail.map restore ++ _) ((restore slot).step s) =
      execute (tail.map reloadShort ++ _) ((reloadShort slot).step t)
    apply ih
    · cases s; cases t
      cases regs; cases memory
      rfl
    · exact memory

private theorem native_leave (s : CPU) : run leaveFrame s = execute (callerLeave 832) s :=
  suffix_width_independent frameSlots s s rfl rfl

private theorem run_restore_status (slots : List FrameSlot) (s : CPU)
    (valid : ∀ slot ∈ slots, slot.register ≠ 10#5) :
    (run (slots.map restore) s).reg 10#5 = s.reg 10#5 := by
  induction slots generalizing s with
  | nil => rfl
  | cons head rest ih =>
    change (run (rest.map restore) ((restore head).step s)).reg 10#5 = _
    rw [ih _ (fun slot h => valid slot (List.mem_cons_of_mem _ h))]
    change ((s.advance 4).put head.register _).reg 10#5 = _
    rw [reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0), if_neg (Ne.symm (valid head List.mem_cons_self)),
      reg_advance]

private theorem final_status (t : CPU) :
    (run [scalar (.addi 2 2 944#64) 4, scalar .ret 2] t).reg 10#5 = t.reg 10#5 := by
  change ((t.advance 4).put 2 (t.reg 2#5 + 944#64)).reg 10#5 = _
  rw [reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0), if_neg (by decide : (10#5 : Reg) ≠ 2), reg_advance]

private theorem leave_keeps_status (s : CPU) : (run leaveFrame s).reg 10#5 = s.reg 10#5 := by
  have restored := run_restore_status frameSlots s (by decide +kernel)
  have seq (a b : List Op) : run (a ++ b) s = run b (run a s) := by
    simp only [run, List.foldl_append]
  rw [leaveFrame, seq]
  exact (final_status _).trans restored

private theorem poly_grants (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (rights : Crypto.Poly1305.RISCV64.DataGrants code s) : DataGrants (code.map extend) s := by
  induction code generalizing s with
  | nil => exact trivial
  | cons op tail ih => exact ⟨rights.1, ih (op.step s) rights.2⟩

private def restoreSlot (slot : FrameSlot) : Crypto.Poly1305.RISCV64.Op :=
  Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2 (savedOffset 832 slot)) 4

private theorem restore_events (slots : List FrameSlot) (s : CPU)
    (kept : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataEvents (slots.map restoreSlot) s =
      slots.map (fun slot => Access.read (s.reg 2 + savedOffset 832 slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    have stack : ((restoreSlot slot).step s).reg 2#5 = s.reg 2#5 := by
      change ((s.advance 4).put slot.register _).reg 2#5 = _
      rw [reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
        if_neg (Ne.symm (kept slot List.mem_cons_self)), reg_advance]
    change Access.read (s.reg 2#5 + savedOffset 832 slot) .double ::
      dataEvents _ ((restoreSlot slot).step s) = _
    rw [ih _ (fun r member => kept r (List.mem_cons_of_mem _ member))]
    change Access.read (s.reg 2#5 + savedOffset 832 slot) .double ::
      rest.map (fun q => Access.read (((restoreSlot slot).step s).reg 2#5 + savedOffset 832 q) .double) = _
    rw [stack]
    rfl

theorem leave_data (s : CPU)
    (reads : ∀ slot ∈ frameSlots, (Access.read
      (s.reg 2 + BitVec.ofNat 64 (832 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants leaveFrame s := by
  have native : leaveFrame = ((frameSlots.map restoreSlot) ++
      [Crypto.Poly1305.RISCV64.scalar (.addi 2 2 944) 4,
        Crypto.Poly1305.RISCV64.scalar .ret 2]).map extend := by decide +kernel
  rw [native]
  apply poly_grants
  apply data_grants_of_events
  rw [dataEvents_append, restore_events _ _ (by decide +kernel)]
  change ∀ p, p ∈ (frameSlots.map fun slot => Access.read (s.reg 2 + savedOffset 832 slot) .double) ++ [] → _
  simp only [List.append_nil]
  intro access member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  exact reads slot present

structure Returned (entry body out : CPU) : Prop where
  pc : out.pc = entry.reg 1#5
  stack : out.reg 2#5 = entry.reg 2
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register
  memory : out.mem = body.mem
  result : out.reg 10#5 = body.reg 10

theorem leave_effect (s body : CPU) (sp : body.reg 2#5 = s.reg 2#5 - 944#64)
    (link : (s.reg 1).toNat % 2 = 0)
    (retained : ∀ i : Fin 13, body.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register) : Returned s body (run leaveFrame body) := by
  have status := leave_keeps_status body
  have runEq := native_leave body
  rw [runEq]
  refine ⟨?_, ?_, ?_, caller_return_memory 832 body, runEq ▸ status⟩
  · rw [caller_return_pc]
    have ra := retained ⟨0, by decide⟩
    have base : body.reg 2#5 + BitVec.ofNat 64 832 = savedBase s + BitVec.ofNat 64 (8 * (0 : Nat)) := by
      rw [sp, savedBase]
      bv_omega
    rw [base, ra]
    exact aligned_link _ link
  · rw [caller_return_stack, sp]
    bv_omega
  · intro i
    rw [caller_return_slot 832 body _ (frameSlot_mem i), frameSlotAddress,
      Crypto.Poly1305.RISCV64.savedOffset, sp, frameSlot_index i]
    have base : s.reg 2#5 - 944#64 + BitVec.ofNat 64 (832 + 8 * i.val) =
        savedBase s + BitVec.ofNat 64 (8 * i.val) := by
      rw [savedBase, BitVec.ofNat_add]
      bv_omega
    rw [base]
    exact retained i

end Discv5.Imported.Secp256k1Verify.RISCV64
