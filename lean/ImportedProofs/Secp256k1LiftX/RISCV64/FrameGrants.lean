import ImportedProofs.Secp256k1LiftX.RISCV64.Reject
import Proofs.Poly1305.RISCV64MacStart

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave reservedStack savedOffset caller_enter_data
  dataEvents dataEvents_append data_grants_of_events)
open Crypto.RISCV64.Linked (Replay)

private def extend (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

private theorem poly_grants (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (rights : Crypto.Poly1305.RISCV64.DataGrants code s) : DataGrants (code.map extend) s := by
  induction code generalizing s with
  | nil => exact trivial
  | cons op tail ih => exact ⟨rights.1, ih (op.step s) rights.2⟩

private theorem native_enter : enterCode = (callerEnter 192).map extend := by decide +kernel
private theorem native_leave : leaveCode = (callerLeave 192).map extend := by decide +kernel

theorem enter_grants (s : CPU)
    (writes : ∀ slot ∈ frameSlots, (Access.write
      (s.reg 2 - 304#64 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants enterCode s := by
  rw [native_enter]
  apply poly_grants
  apply data_grants_of_events
  rw [caller_enter_data]
  intro access member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  exact writes slot present

private def restoreSlot (slot : FrameSlot) : Crypto.Poly1305.RISCV64.Op :=
  Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2 (savedOffset 192 slot)) 2

private theorem restore_events (slots : List FrameSlot) (s : CPU)
    (kept : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataEvents (slots.map restoreSlot) s =
      slots.map (fun slot => Access.read (s.reg 2 + savedOffset 192 slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    have stack : ((restoreSlot slot).step s).reg 2 = s.reg 2 := by
      change ((s.advance 2).put slot.register _).reg 2 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0),
        if_neg (show (2 : Reg) ≠ slot.register from Ne.symm (kept slot List.mem_cons_self)), Crypto.RISCV64.reg_advance]
    change Access.read (s.reg 2 + savedOffset 192 slot) .double ::
      dataEvents _ ((restoreSlot slot).step s) = _
    rw [ih _ (fun r member => kept r (List.mem_cons_of_mem _ member)), stack]
    rfl

theorem leave_grants (s : CPU)
    (reads : ∀ slot ∈ frameSlots, (Access.read
      (s.reg 2 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants leaveCode s := by
  rw [native_leave]
  apply poly_grants
  apply data_grants_of_events
  have epilogue : callerLeave 192 = frameSlots.map restoreSlot ++
      [Crypto.Poly1305.RISCV64.scalar (.addi 2 2 304) 2, Crypto.Poly1305.RISCV64.scalar .ret 2] := rfl
  rw [epilogue, dataEvents_append, restore_events _ _ (by decide +kernel)]
  change ∀ p, p ∈ (frameSlots.map fun slot => Access.read (s.reg 2 + savedOffset 192 slot) .double) ++ [] → _
  simp only [List.append_nil]
  intro access member
  obtain ⟨slot, present, rfl⟩ := List.mem_map.mp member
  exact reads slot present

theorem setup_grants (s : CPU) : DataGrants setup s := by
  repeat' constructor

theorem tag_grants (s : CPU) (read : (Access.read (s.reg 18) .byte).permitted s.mem = true) :
    DataGrants tagCode s := by
  change ([Access.read (s.reg 18 + 0#64) .byte].all _ = true) ∧ _
  refine ⟨?_, ?_⟩
  · simpa only [BitVec.add_zero, List.all_cons, List.all_nil, Bool.and_true] using read
  · repeat' constructor

theorem Grants.after {base : Addr} {s t : CPU} {trace : List (List Access)}
    (entry : Grants base s) (path : Replay (images base) s trace t) : Grants base t where
  loaded := path.keeps_code entry.loaded
  executable := by
    have original : Crypto.Poly1305.RISCV64.CodeGrants ((images base).bytes .lift) ((images base).address .lift) s := by
      simpa only [images, Routine.bytes, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] using entry.executable
    simpa only [images, Routine.bytes, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using path.keeps_exec original

end Discv5.Imported.Secp256k1LiftX.RISCV64
