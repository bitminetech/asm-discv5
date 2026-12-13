import ImportedProofs.Secp256k1PointAdd.RISCV64.EntryMemory

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute DataGrants)
open Crypto.P256.ModPow.RISCV64 (load allowed_after)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots aligned_link)
open Secp256k1PointAffine.RISCV64 (plain_grants)

def restoreOne (slot : FrameSlot) : Op :=
  load slot.register 2 (BitVec.ofNat 64 (448 + 8 * slot.index)) (spillWidth slot)

def returnTail : List Op := [scalar (.addi 2 2 560) 4, scalar .ret 2]

def restore : List Op := frameSlots.map restoreOne ++ returnTail

def publish : List Op := Crypto.X25519.Invert.RISCV64.copyPrefix 2 9 352 0 2 4 12

theorem leave_shape : leave = publish ++ restore := by decide +kernel

private theorem slots_valid (slot : FrameSlot) (hit : slot ∈ frameSlots) :
    slot.register ≠ (2 : Reg) ∧ slot.index < 13 := by
  have shape : ∀ s ∈ frameSlots, s.register ≠ (2 : Reg) ∧ s.index < 13 := by decide +kernel
  exact shape slot hit

theorem restore_grants (s : CPU)
    (read : ∀ i < 13,
      (Access.read (s.reg 2 + BitVec.ofNat 64 (448 + 8 * i)) .double).permitted s.mem = true) :
    DataGrants restore s := by
  have generic (slots : List FrameSlot) (t : CPU)
      (incl : ∀ slot ∈ slots, slot ∈ frameSlots)
      (read : ∀ i < 13,
        (Access.read (t.reg 2 + BitVec.ofNat 64 (448 + 8 * i)) .double).permitted t.mem = true) :
      DataGrants (slots.map restoreOne ++ returnTail) t := by
    induction slots generalizing t with
    | nil => exact ⟨rfl, rfl, trivial⟩
    | cons slot rest ih =>
      let op := restoreOne slot
      have valid := slots_valid slot (incl slot List.mem_cons_self)
      change ((op.accesses t).drop 1).all (Access.permitted t.mem) = true ∧
        DataGrants (rest.map restoreOne ++ returnTail) (op.step t)
      refine ⟨?_, ih _ (fun next hit => incl next (List.mem_cons_of_mem _ hit)) ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨read _ valid.2, rfl⟩
      · intro i hi
        have sp : (op.step t).reg 2 = t.reg 2 := by
          change ((t.advance (spillWidth slot)).put slot.register _).reg 2 = _
          rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_neg (Ne.symm valid.1)]
          rfl
        rw [sp]
        exact allowed_after op t _ (read i hi)
  exact generic frameSlots s (fun _ h => h) read

theorem restore_memory (s : CPU) : (execute restore s).mem = s.mem := by
  have generic (slots : List FrameSlot) (t : CPU) :
      (execute (slots.map restoreOne ++ returnTail) t).mem = t.mem := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot rest ih => exact ih ((restoreOne slot).step t)
  exact generic frameSlots s

private theorem tail_stack (s : CPU) : (execute returnTail s).reg 2 = s.reg 2 + 560#64 := by
  change ((s.advance 4).put 2 (s.reg 2 + 560#64)).reg 2 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_pos rfl]

private theorem tail_pc (s : CPU) : (execute returnTail s).pc = s.reg 1 &&& ~~~(1 : Addr) := by
  change ((s.advance 4).put 2 (s.reg 2 + 560#64)).reg 1 &&& ~~~(1 : Addr) = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (1 : Reg) ≠ 0), if_neg (by decide : (1 : Reg) ≠ 2)]
  rfl

private theorem tail_register (s : CPU) (r : Reg) (nonzero : r ≠ 0) (other : r ≠ 2) :
    (execute returnTail s).reg r = s.reg r := by
  change ((s.advance 4).put 2 (s.reg 2 + 560#64)).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg nonzero, if_neg other]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem restores (s : CPU) (valuesFor : Reg → Addr) (values : ∀ slot ∈ frameSlots,
    s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index)) = valuesFor slot.register)
    (aligned : (valuesFor 1).toNat % 2 = 0) :
    let out := execute restore s
    out.reg 2 = s.reg 2 + 560#64 ∧ out.pc = valuesFor 1 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = valuesFor slot.register) := by
  have tEq : execute restore s = execute returnTail (execute (frameSlots.map restoreOne) s) := by
    unfold restore
    exact List.foldl_append
  let t := execute (frameSlots.map restoreOne) s
  have pEq : t.reg 2 = s.reg 2 := by
    have generic (slots : List FrameSlot) (u : CPU) (incl : ∀ slot ∈ slots, slot ∈ frameSlots) :
        (execute (slots.map restoreOne) u).reg 2 = u.reg 2 := by
      induction slots generalizing u with
      | nil => rfl
      | cons head rest ih =>
        rw [List.map_cons, execute_cons, ih _ (fun n hit => incl n (List.mem_cons_of_mem _ hit))]
        change ((u.advance (spillWidth head)).put head.register _).reg 2 = _
        rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0),
          if_neg (Ne.symm (slots_valid head (incl head List.mem_cons_self)).1)]
        rfl
    exact generic _ _ (fun _ h => h)
  have tRegs : ∀ slot ∈ frameSlots, t.reg slot.register = valuesFor slot.register := by
    have generic (slots : List FrameSlot) (u : CPU)
        (incl : ∀ slot ∈ slots, slot ∈ frameSlots)
        (value : ∀ slot ∈ frameSlots,
          u.mem.read64 (u.reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index)) = valuesFor slot.register) :
        ∀ slot ∈ frameSlots, slot ∈ slots ∨ u.reg slot.register = valuesFor slot.register →
          (execute (slots.map restoreOne) u).reg slot.register = valuesFor slot.register := by
      induction slots generalizing u with
      | nil =>
        intro slot hit h
        exact h.resolve_left (by simp)
      | cons head rest ih =>
        intro slot hit done
        rw [List.map_cons, execute_cons]
        have hslot := slots_valid head (incl head List.mem_cons_self)
        have sp : ((restoreOne head).step u).reg 2 = u.reg 2 := by
          change ((u.advance (spillWidth head)).put head.register _).reg 2 = _
          rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_neg (Ne.symm hslot.1)]
          rfl
        apply ih _ (fun next h => incl next (List.mem_cons_of_mem _ h))
        · intro n hn
          rw [sp]
          exact value n hn
        · exact hit
        · by_cases same : slot.register = head.register
          · right
            have nonzero : ∀ a ∈ frameSlots, a.register ≠ (0 : Reg) := by decide +kernel
            change ((u.advance (spillWidth head)).put head.register _).reg slot.register = _
            rw [Crypto.RISCV64.reg_put, if_neg (nonzero slot hit), if_pos same]
            change u.mem.read64 _ = _
            exact (value head (incl head List.mem_cons_self)).trans (congrArg valuesFor same.symm)
          · rcases done with listed | known
            · rcases List.mem_cons.mp listed with rfl | later
              · exact (same rfl).elim
              · exact Or.inl later
            · right
              have nonzero : ∀ a ∈ frameSlots, a.register ≠ (0 : Reg) := by decide +kernel
              change ((u.advance (spillWidth head)).put head.register _).reg slot.register = _
              rw [Crypto.RISCV64.reg_put, if_neg (nonzero slot hit), if_neg same]
              exact known
    exact fun slot hit => generic frameSlots s (fun _ h => h) values slot hit (.inl hit)
  rw [tEq]
  have ret : t.reg 1 = valuesFor 1 := tRegs ⟨0, 1#5⟩ (by decide)
  refine ⟨(tail_stack t).trans (congrArg (· + 560#64) pEq), ?_, ?_⟩
  · rw [tail_pc, ret, aligned_link _ aligned]
  · intro slot hit
    have nonzero : ∀ a ∈ frameSlots, a.register ≠ (0 : Reg) := by decide +kernel
    exact (tail_register t _ (nonzero slot hit) (slots_valid slot hit).1).trans (tRegs slot hit)

end Discv5.Imported.Secp256k1PointAdd.RISCV64
