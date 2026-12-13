import ImportedProofs.Secp256k1PointMul.X86_64.SelectLoop
import ImportedProofs.Secp256k1PointMul.X86_64.Entry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Secp256k1PointAdd.X86_64 (Readable Writable)

private def selectionAccess (s : Cpu) : Nat → List DataAccess
  | 0 => [⟨false, selectAddress s, 8⟩]
  | 1 => [⟨false, selectAddress s + 96#64, 8⟩]
  | 5 => [⟨true, selectAddress s, 8⟩]
  | _ => []

private theorem selection_observations (s : Cpu) (live : s.ms = none) (i : Fin 9) :
    wrapperAccesses (execute (selectionCode.take i.val) s) selectionCode[i.val] =
      some (selectionAccess s i.val) := by
  have retain := i.isLt
  have allCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  rcases allCases with h | h | h | h | h | h | h | h | h <;>
    rw [show i = ⟨_, h ▸ i.isLt⟩ from Fin.ext h]
  · change some [DataAccess.mk false (s.regs.get .rsp + s.regs.get .rcx * 8#64 + 0#64) 8] = _
    rw [BitVec.add_zero]
    rfl
  · simp only [selectionCode, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_mem .q .rdx _ live rfl]
    change some [DataAccess.mk false
      ((s.regs.set .rdx _).get .rsp + (s.regs.set .rdx _).get .rcx * 8#64 + 96#64) 8] = _
    simp (config := {decide := true}) [Regs.get_set_ne, selectionAccess, selectAddress]
  · rfl
  · rfl
  · rfl
  · simp only [selectionCode, List.take_succ_cons, List.take_zero, execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_mem .q .rdx _ live rfl, step_mov_reg_mem .q .rsi _ (by exact live) rfl,
      step_xor_reg_reg .q .rsi .rdx (by exact live), step_and_reg_reg .q .rsi .rax (by exact live),
      step_xor_reg_reg .q .rdx .rsi (by exact live)]
    change some [DataAccess.mk true (_ + _ * 8#64 + 0#64) 8] = _
    simp (config := {decide := true}) [Regs.get_set_ne, selectionAccess, selectAddress]
  · rfl
  · rfl
  · rfl

private theorem grants_of_observed {a : Authority} (ops : List Instr) (s : Cpu)
    (admitted : ∀ (i : Fin ops.length), ∃ data,
      wrapperAccesses (execute (ops.take i.val) s) ops[i.val] = some data ∧
      ∀ x ∈ data, ∀ p, DataByte x p → canonical p = true ∧
      (if x.write then a.writable p else a.readable p)) : WrapperGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op rest ih =>
    refine ⟨admitted ⟨0, by simp⟩, ih _ ?_⟩
    intro i
    exact admitted ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem selection_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (lo : ∀ p, DataByte ⟨false, selectAddress s, 8⟩ p → canonical p = true ∧ a.readable p)
    (hi : ∀ p, DataByte ⟨false, selectAddress s + 96#64, 8⟩ p → canonical p = true ∧ a.readable p)
    (write : ∀ p, DataByte ⟨true, selectAddress s, 8⟩ p → canonical p = true ∧ a.writable p) :
    WrapperGrants a selectionCode s := by
  apply grants_of_observed
  intro i
  refine ⟨_, selection_observations s live i, ?_⟩
  have retain := i.isLt
  change i.val < 9 at retain
  have allCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
  intro x member p hit
  rcases allCases with h | h | h | h | h | h | h | h | h <;>
    simp only [h, selectionAccess, List.mem_singleton, List.not_mem_nil] at member
  · subst x
    exact lo p hit
  · subst x
    exact hi p hit
  · subst x
    exact write p hit

def selectEvents (s : Cpu) : Nat → List Event
  | 0 => []
  | n + 1 => selectEvents s n ++ wrapperEvents selectionCode (selectPrefix s n)

theorem selectEvents_length (s : Cpu) (n : Nat) : (selectEvents s n).length = n * 9 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selectEvents, List.length_append, ih, wrapperEvents_length, Nat.succ_mul]; rfl

theorem selection_replay {base : Val} (inv : Invocation base) {s : Cpu} {bit : Bool}
    (entry : SelectInput base s bit) (active : s.regs.get .rsp = coreSP inv.cpu)
    (image : loaded instructions base s) (n : Nat) (bound : n ≤ 12) :
    LinkedReplay (familyAt base) inv.authority s (selectEvents s n) (selectPrefix s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have before := selectPrefix_effect entry n (by omega)
    have replay := ih (by omega)
    let t := selectPrefix s n
    have pc : t.rip = base + 0x158#64 := by
      rw [show t.rip = _ from before.pc, if_pos (by omega : n < 12)]
    have addr : selectAddress t = coreSP inv.cpu + BitVec.ofNat 64 (8*n) := by
      rw [selectAddress, before.retained .rsp (by decide) (by decide) (by decide), active,
        before.index, ← BitVec.ofNat_mul, Nat.mul_comm n]
    have lo : selectAddress t = (localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (8*n) := by
      rw [addr, local_base]
      simp [Local.offset]
    have hi : selectAddress t + 96#64 =
        (localRegion inv.cpu .candidate).base + BitVec.ofNat 64 (8*n) := by
      rw [addr, local_base]
      simp only [Local.offset, BitVec.add_assoc]
      rw [BitVec.add_comm (BitVec.ofNat 64 (8*n))]
    have slotRead (slot : Local) : Readable inv.authority (localRegion inv.cpu slot) :=
      fun p hit => inv.stackRead p (local_inside inv.stackValid slot p hit)
    have slotWrite : Writable inv.authority (localRegion inv.cpu .accumulator) :=
      fun p hit => inv.stackWrite p (local_inside inv.stackValid .accumulator p hit)
    have rights := selection_grants (a := inv.authority) t before.live
      (by
        rw [lo]
        apply Secp256k1PointAdd.X86_64.Readable.window (slotRead .accumulator) (local_valid inv.stackValid _)
        change 8*n+8 ≤ 96
        omega)
      (by
        rw [hi]
        apply Secp256k1PointAdd.X86_64.Readable.window (slotRead .candidate) (local_valid inv.stackValid _)
        change 8*n+8 ≤ 96
        omega)
      (by
        rw [lo]
        apply Secp256k1PointAdd.X86_64.Writable.window slotWrite (local_valid inv.stackValid _)
        change 8*n+8 ≤ 96
        omega)
    have after := selectPrefix_effect entry (n+1) bound
    have next := fragment_replay selection_decodes pc
      (replay.keeps_code (inv.code .wrapper) image) (inv.code .wrapper) rights after.live
    exact replay.append next

theorem selection_public {base : Val} {s t : Cpu} {secretS secretT : Bool}
    (left : SelectInput base s secretS) (right : SelectInput base t secretT)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp) (n : Nat) (bound : n ≤ 12) :
    selectEvents s n = selectEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := selectPrefix_effect left n (by omega)
    have b := selectPrefix_effect right n (by omega)
    have aNext := selectPrefix_effect left (n+1) bound
    have bNext := selectPrefix_effect right (n+1) bound
    let x := selectPrefix s n
    let y := selectPrefix t n
    have pc : x.rip = y.rip := a.pc.trans b.pc.symm
    have addr : selectAddress x = selectAddress y := by
      unfold x y
      simp only [selectAddress, a.index, b.index,
        a.retained .rsp (by decide) (by decide) (by decide),
        b.retained .rsp (by decide) (by decide) (by decide), sameStack]
    rw [selectEvents, selectEvents, ih (by omega)]
    apply congrArg (_ ++ ·)
    apply fragment_public selection_decodes pc aNext.live bNext.live
    intro i
    rw [selection_observations x a.live i, selection_observations y b.live i]
    unfold selectionAccess
    split <;> first | rw [addr] | rfl

end Discv5.Imported.Secp256k1PointMul.X86_64
