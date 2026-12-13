import ImportedProofs.Secp256k1LiftX.RISCV64.Frame

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance memory_put memory_advance)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index frameSlot_mem
  setPC setPC_reg setPC_pc setPC_mem aligned_link)

set_option maxRecDepth 12000

private def address (slot : FrameSlot) (s : CPU) : Addr :=
  s.reg 2 + BitVec.ofNat 64 (192 + 8 * slot.index)

private def reload (slot : FrameSlot) (s : CPU) : CPU :=
  (s.advance 2).put slot.register (s.mem.read64 (address slot s))

private theorem restore_effect (slot : FrameSlot) (s : CPU) : (restore slot).step s = reload slot s := rfl

private def ready (slots : List FrameSlot) (s : CPU) : CPU :=
  slots.foldl (fun t slot => reload slot t) s

private theorem replay_restore (slots : List FrameSlot) (s : CPU) :
    run (slots.map restore) s = ready slots s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change run (tail.map restore) ((restore slot).step s) = ready tail (reload slot s)
    rw [restore_effect]
    exact ih _

private theorem ready_memory (slots : List FrameSlot) (s : CPU) :
    (ready slots s).mem = s.mem := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (ready tail (reload slot s)).mem = _
    rw [ih, reload, memory_put, memory_advance]

private theorem reload_keeps (s : CPU) (slot : FrameSlot) (reg : Reg) (other : slot.register ≠ reg) :
    (reload slot s).reg reg = s.reg reg := by
  rw [reload, reg_put, if_neg (Ne.symm other), reg_advance]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem ready_keeps (slots : List FrameSlot) (s : CPU) (reg : Reg)
    (other : ∀ slot ∈ slots, slot.register ≠ reg) : (ready slots s).reg reg = s.reg reg := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (ready tail (reload slot s)).reg reg = _
    exact (ih _ (fun q h => other q (List.mem_cons_of_mem _ h))).trans
      (reload_keeps _ _ _ (other slot List.mem_cons_self))

private theorem slots_valid : ∀ slot ∈ frameSlots, slot.register ≠ 0 ∧ slot.register ≠ 2 := by
  decide +kernel

private theorem ready_slot (s : CPU) (q : FrameSlot) (inside : q ∈ frameSlots) :
    (ready frameSlots s).reg q.register = s.mem.read64 (address q s) := by
  have unique : (frameSlots.map FrameSlot.register).Nodup := by decide +kernel
  have general (slots : List FrameSlot) (t : CPU) (hit : q ∈ slots)
      (unique : (slots.map FrameSlot.register).Nodup)
      (valid : ∀ slot ∈ slots, slot.register ≠ 0 ∧ slot.register ≠ 2) :
      (ready slots t).reg q.register = t.mem.read64 (address q t) := by
    induction slots generalizing t with
    | nil => simp at hit
    | cons head tail ih =>
      change (ready tail (reload head t)).reg q.register = _
      have headValid := valid head List.mem_cons_self
      have tailValid (slot : FrameSlot) (h : slot ∈ tail) :=
        valid slot (List.mem_cons_of_mem _ h)
      rw [List.map_cons, List.nodup_cons] at unique
      rcases List.mem_cons.mp hit with same | later
      · subst head
        rw [ready_keeps _ _ _ (fun slot h equal => unique.1 (List.mem_map.mpr ⟨slot, h, equal⟩)),
          reload, reg_put, if_neg headValid.1, if_pos rfl]
      · rw [ih _ later unique.2 tailValid, reload, memory_put, memory_advance, address, address]
        rw [reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_neg (Ne.symm headValid.2), reg_advance]
        rfl
  exact general frameSlots s inside unique slots_valid

private def finished (s : CPU) : CPU :=
  let restored := ready frameSlots s
  let popped := (restored.advance 2).put 2 (restored.reg 2 + 304#64)
  setPC popped (restored.reg 1 &&& ~~~(1 : Addr))

private theorem leave_run (s : CPU) : run leaveCode s = finished s := by
  have append (a b : List Op) : run (a ++ b) s = run b (run a s) := by
    simp only [run, List.foldl_append]
  rw [leaveCode, append, replay_restore]
  unfold finished
  generalize ready frameSlots s = restored
  change setPC ((restored.advance 2).put 2 (restored.reg 2 + 304#64))
    (((restored.advance 2).put 2 (restored.reg 2 + 304#64)).reg 1 &&& ~~~(1 : Addr)) = _
  rw [reg_put, if_neg (by decide : (1 : Reg) ≠ 0), if_neg (by decide : (1 : Reg) ≠ 2), reg_advance]

structure Returned (entry body out : CPU) : Prop where
  pc : out.pc = entry.reg 1
  stack : out.reg 2 = entry.reg 2
  restored : ∀ i : Fin 13, out.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register
  memory : out.mem = body.mem
  result : out.reg 10 = body.reg 10

theorem leave_effect (s body : CPU) (sp : body.reg 2 = s.reg 2 - 304#64)
    (link : (s.reg 1).toNat % 2 = 0)
    (retained : ∀ i : Fin 13, body.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register) : Returned s body (run leaveCode body) := by
  rw [leave_run]
  have saveAddress (i : Fin 13) : address (frameSlot i.val) body =
      savedBase s + BitVec.ofNat 64 (8 * i.val) := by
    rw [address, savedBase, frameSlot_index i, sp, BitVec.ofNat_add]
    bv_omega
  have restored (i : Fin 13) :
      (ready frameSlots body).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
    rw [ready_slot _ _ (frameSlot_mem i), saveAddress]
    exact retained i
  have status : ∀ slot ∈ frameSlots, slot.register ≠ 10 := by decide +kernel
  have savedSP := ready_keeps frameSlots body 2 (fun slot h => (slots_valid slot h).2)
  constructor
  · rw [finished, setPC_pc, show (ready frameSlots body).reg 1 = s.reg 1 from restored ⟨0, by decide⟩]
    exact aligned_link _ link
  · rw [finished, setPC_reg, reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_pos rfl, savedSP, sp,
      BitVec.sub_add_cancel]
  · intro i
    have valid := slots_valid (frameSlot i.val) (frameSlot_mem i)
    rw [finished, setPC_reg, reg_put, if_neg valid.1, if_neg valid.2, reg_advance]
    exact restored i
  · rw [finished, setPC_mem, memory_put, memory_advance, ready_memory]
  · rw [finished, setPC_reg, reg_put, if_neg (by decide : (10 : Reg) ≠ 0),
      if_neg (by decide : (10 : Reg) ≠ 2), reg_advance]
    exact ready_keeps _ _ _ status

end Discv5.Imported.Secp256k1LiftX.RISCV64
