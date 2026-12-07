import Proofs.Discv5ENRTextDecodeRISCV64StackMemory
import Proofs.Discv5ENRTextDecodeRISCV64Enter

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)
open Discv5.Bucket.RISCV64 (restoreValue savedGpr snapshot slotAddress stack stackPointer destination destination_type saved_put)

private theorem shifted_restore (s start : Machine) (base : Address) (n : Nat) :
    restored s start base n = Discv5.Bucket.RISCV64.restored s start (base + 274#64) n := by
  have pc (i : Nat) : restorePC base i = Discv5.Bucket.RISCV64.restorePC (base + 274#64) i := by
    unfold restorePC Discv5.Bucket.RISCV64.restorePC
    rw [BitVec.add_assoc,show 274#64 = BitVec.ofNat 64 274 from rfl,← BitVec.ofNat_add]
    congr 2 <;> omega
  induction n with
  | zero => rfl
  | succ n ih => simp only [restored,Discv5.Bucket.RISCV64.restored,ih,pc]

theorem restored_mem (s start : Machine) (base : Address) (n : Nat) :
    (restored s start base n).mem = start.mem := by
  rw [shifted_restore]
  exact Discv5.Bucket.RISCV64.restored_mem _ _ _ _

theorem restored_keeps {s start : Machine} {base : Address} (n : Nat) (r : Register)
    (other : r = .x2 ∨ r = .x10) :
    (restored s start base n).regs.get? r = start.regs.get? r := by
  rw [shifted_restore]
  exact Discv5.Bucket.RISCV64.restored_keep _ _ _ _ _ other

private theorem saved_read (s : Machine) (i : Nat) (fit : i < 13) :
    savedGpr s i = (s.regs.get? (destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by
    cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

private theorem restore_saved (s : Machine) (i j : Nat) (v : Address) (fi : i < 13) (fj : j < 13) :
    savedGpr (restoreValue s i v) j = (if j = i then some v else savedGpr s j) := by
  by_cases hit : j = i
  · subst j
    rw [if_pos rfl,saved_read _ i fi,restoreValue,read_put]
    simp
  · rw [if_neg hit,saved_read _ j fj,saved_read _ j fj,restoreValue,read_put_other]
    intro same
    have finite : ∀ i j : Fin 13, destination i.val = destination j.val → i = j := by decide +kernel
    exact hit (congrArg Fin.val (finite ⟨j,fj⟩ ⟨i,fi⟩ same))

theorem restored_saved {s start : Machine} {base : Address}
    (n : Nat) (fit : n ≤ 13) (i : Nat) (isSaved : i < n)
    (known : (savedGpr s i).isSome) :
    savedGpr (restored s start base n) i = savedGpr s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold restored
    rw [saved_put .PC _ _ (.inl rfl),restore_saved _ _ _ _ (by omega) (by omega)]
    by_cases hit : i = n
    · rw [if_pos hit,hit]
      subst i
      unfold snapshot
      cases e : savedGpr s n with
      | none => simp [e] at known
      | some value => rfl
    · rw [if_neg hit,saved_put .nextPC _ _ (.inr (.inl rfl))]
      exact ih (by omega) (by omega)

structure EpilogueGrant (p : Placement) (initial start : Machine) (base : Address) : Prop where
  pc : start.regs.get? .PC = some (restorePC base 0)
  stackReg : start.regs.get? .x2 = some (stack initial).base
  intact : StackIntact p initial start base
  mapping : StackMapping p initial
  slots : ∀ i < 13, (slotAddress initial i).toNat % 8 = 0
  fetchSlot : ∀ i < 13, ExecutionBoundary p (restored initial start base i) base
  readSlot : ∀ i < 13, ReadBoundary p
    (put (restored initial start base i) .nextPC (restorePC base (i+1))) (slotAddress initial i) 8
  release : ExecutionBoundary p (restored initial start base 13) base

/-- Read back the exact original stack values under the same physical mapping
used for the spills. The grant provides access to the slot, not its value. -/
theorem epilogue_prefix {p : Placement} {s start : Machine} {base : Address}
    (entry : EpilogueGrant p s start base) (n : Nat) (bound : n ≤ 13) :
    RunsFor base n start (restored s start base n) := by
  apply restore_prefix
  · refine ⟨entry.pc,entry.fetchSlot,?_⟩
    intro i fit
    let t := restored s start base i
    let u := put t .nextPC (restorePC base (i+1))
    change (vmem_read (.Regidx 2) ((BitVec.ofNat 12 (8 * i)).signExtend 64) 8 (.Load .Data) false false false).run u =
      .ok (.Ok (snapshot s i)) u
    have ptr : GPR.x2.get u = some (stack s).base := by
      change u.regs.get? .x2 = _
      exact (read_put_other _ _ _ _ (by decide)).trans ((restored_keeps i .x2 (.inl rfl)).trans entry.stackReg)
    have off : (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
      have finite : ∀ i : Fin 13,
          (BitVec.ofNat 12 (8 * i.val)).signExtend 64 = BitVec.ofNat 64 (8 * i.val) := by decide +kernel
      exact finite ⟨i,fit⟩
    have address : (stack s).base + (BitVec.ofNat 12 (8 * i)).signExtend 64 = slotAddress s i := by
      rw [off]
      rfl
    have intact : StackIntact p s u base := by
      have same : u.mem = start.mem := restored_mem _ _ _ _
      intro j hj k hk
      rw [same]
      exact entry.intact j hj k hk
    have read := loadWord_from_grant (entry.readSlot i fit) .x2 _ ptr address (entry.slots i fit)
    rw [saved_word entry.mapping intact i fit] at read
    exact read
  · exact bound

theorem epilogue_restore {p : Placement} {s start : Machine} {base : Address}
    (entry : EpilogueGrant p s start base) : RunsFor base 13 start (restored s start base 13) :=
  epilogue_prefix entry 13 (by decide)

def released (initial start : Machine) (base : Address) :=
  linear (restored initial start base 13) .x2 (stackPointer initial) (base+354#64)

def returned (initial start : Machine) (base link : Address) :=
  put (put (put (released initial start base) .nextPC (base+356#64)) .nextPC link) .PC link

structure ReturnGrant (p : Placement) (initial start : Machine) (base link : Address) : Prop where
  restore : EpilogueGrant p initial start base
  linkReg : initial.regs.get? .x1 = some link
  destination : Sail.BitVec.access link 0 = 0#1
  knownSaved : ∀ i < 13, (savedGpr initial i).isSome
  fetchReturn : ExecutionBoundary p (released initial start base) base
  compressed : let s := put (released initial start base) .nextPC (base+356#64)
    (currentlyEnabled .Ext_Zca).run s = .ok true s
  landingPads : let s := put (released initial start base) .nextPC (base+356#64)
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

theorem finish_return {p : Placement} {a : Machine} {base sp link : Address}
    (release : ExecutionBoundary p a base) (atPC : a.regs.get? .PC = some (base+352#64))
    (stack : a.regs.get? .x2 = some (sp-112#64)) (savedLink : a.regs.get? .x1 = some link)
    (aligned : Sail.BitVec.access link 0 = 0#1)
    (fetch : ExecutionBoundary p (linear a .x2 sp (base+354#64)) base)
    (compressed : let u := put (linear a .x2 sp (base+354#64)) .nextPC (base+356#64)
      (currentlyEnabled .Ext_Zca).run u = .ok true u)
    (landing : let u := put (linear a .x2 sp (base+354#64)) .nextPC (base+356#64)
      (currentlyEnabled .Ext_Zicfilp).run u = .ok false u) :
    let b := linear a .x2 sp (base+354#64)
    let final := put (put (put b .nextPC (base+356#64)) .nextPC link) .PC link
    RunsFor base 2 a final ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x2 = some sp ∧ final.regs.get? .x10 = a.regs.get? .x10 ∧
      final.mem = a.mem := by
  intro b final
  have first : (retireWithin base).run a = .ok true b := release_stack release atPC stack
  have pc : b.regs.get? .PC = some (base+354#64) := read_put _ _ _
  have saved : GPR.x1.get b = some link :=
    (linear_get_other _ _ _ _ _ (by decide)).trans savedLink
  have second : (retireWithin base).run b = .ok true final :=
    return_link fetch pc saved aligned compressed landing
  refine ⟨.snoc (.snoc (.done _) first) second,read_put _ _ _,?_,?_,?_⟩
  · change GPR.x2.get final = _
    simp only [final,GPR.get_pc,GPR.get_next]
    exact linear_get_same _ _ _ _ (by decide)
  · change GPR.x10.get final = GPR.x10.get a
    simp only [final,GPR.get_pc,GPR.get_next]
    exact linear_get_other _ _ _ _ _ (by decide)
  · exact linear_memory _ _ _ _

theorem restored_pc_last {s start : Machine} {base : Address} :
    (restored s start base 13).regs.get? .PC = some (base+352#64) := by
  change (put _ .PC (base+352#64)).regs.get? .PC = _
  exact read_put _ _ _

theorem call_epilogue {p : Placement} {s start : Machine} {base link : Address}
    (entry : ReturnGrant p s start base link) :
    let final := returned s start base link
    RunsFor base 15 start final ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x2 = some (stackPointer s) ∧
      final.regs.get? .x10 = start.regs.get? .x10 ∧ final.mem = start.mem := by
  intro final
  let a := restored s start base 13
  have stackReg : a.regs.get? .x2 = some (stackPointer s-112#64) :=
    (restored_keeps 13 .x2 (.inl rfl)).trans entry.restore.stackReg
  have linkReg : a.regs.get? .x1 = some link := by
    have linked := restored_saved (s:=s) (start:=start) (base:=base)
      13 (by decide) 0 (by decide) (entry.knownSaved 0 (by decide))
    exact linked.trans entry.linkReg
  have finish : RunsFor base 2 a final ∧ final.regs.get? .PC = some link ∧
      final.regs.get? .x2 = some (stackPointer s) ∧
      final.regs.get? .x10 = a.regs.get? .x10 ∧ final.mem = a.mem :=
    finish_return (a:=a) entry.restore.release restored_pc_last stackReg linkReg
      entry.destination entry.fetchReturn entry.compressed entry.landingPads
  exact ⟨(epilogue_restore entry.restore).trans finish.1,finish.2.1,finish.2.2.1,
    finish.2.2.2.1.trans (restored_keeps 13 .x10 (.inr rfl)),
    finish.2.2.2.2.trans (restored_mem _ _ _ _)⟩

def SavedPreserved (initial final : Machine) : Prop :=
  ∀ i < 13, savedGpr final i = savedGpr initial i

theorem returned_saved {s start : Machine} {base link : Address} (i : Nat) (fit : i < 13)
    (known : (savedGpr s i).isSome) :
    savedGpr (returned s start base link) i = savedGpr s i := by
  unfold returned released linear
  change savedGpr (put (put (put (put (put (put (restored s start base 13) .nextPC
    (base+354#64)) .x2 (stackPointer s)) .PC (base+354#64)) .nextPC (base+356#64)) .nextPC link) .PC link) i = _
  simp only [saved_put .PC _ _ (.inl rfl),saved_put .nextPC _ _ (.inr (.inl rfl)),
    saved_put .x2 _ _ (.inr (.inr rfl))]
  exact restored_saved 13 (by decide) i fit known

end Discv5.ENRTextDecode.RISCV64
