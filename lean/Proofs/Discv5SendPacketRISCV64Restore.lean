import Proofs.Discv5SendPacketRISCV64Readback
import Proofs.Discv5SendPacketRISCV64Scalar
import Proofs.Discv5BucketRISCV64Restore

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view destination destination_type restoreValue restorePC restored restored_mem
  restored_keep restored_pc savedGpr saved_put saveIndex)

set_option Elab.async false
set_option maxRecDepth 6000

structure ReturnReady (p : Placement) (s t : Machine) (base : Address) : Prop where
  pc : t.regs.get? .PC = some (sitePC base 35)
  sp : t.regs.get? .x2 = some (stack s).base
  frame : Frame p s t
  spilled : stackCells p s t

/-- The epilogue restores the same 13 ABI registers in the same order as
`discv5_bucket`, from an instruction sequence displaced by 52 bytes. -/
def restoreBase (base : Address) : Address := base + 42#64

theorem restore_address (base : Address) (n : Nat) :
    restorePC (restoreBase base) n = base + BitVec.ofNat 64 (94 + 2 * n) := by
  unfold restorePC restoreBase
  rw [BitVec.add_assoc, show 42#64 = BitVec.ofNat 64 42 from rfl, ← BitVec.ofNat_add]
  congr 2
  omega

theorem restore_opcode (n : Nat) (fit : n < 13) (i : Fin 50) (index : i.val = 35 + n) :
    (siteAt i).offset = 94 + 2 * n ∧ (siteAt i).encoding.width = 2 ∧
    (siteAt i).scalar = .LOAD (BitVec.ofNat 12 (8 * n), .Regidx 2, .Regidx (saveIndex n), false, 8) := by
  have exactIndex : i = (⟨35 + n, by omega⟩ : Fin 50) := Fin.ext index
  rw [exactIndex]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => omega

private theorem restore_dest (n : Nat) : volatile (destination n) = true := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem restore_npc (n : Nat) : Register.nextPC ≠ destination n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => simp [destination]

private theorem restore_write (t : Machine) (n : Nat) (value : Address) (fit : n < 13) :
    (wX_bits (.Regidx (saveIndex n)) value).run t = .ok () (restoreValue t n value) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

theorem restore_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (base : Address) (n : Nat) :
    Frame p s (restored s t (restoreBase base) n) := by
  induction n with
  | zero => exact frame
  | succ n ih => exact (((ih.put .nextPC _ rfl).put (destination n) _ (restore_dest n)).put .PC _ rfl)

theorem restore_one {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ReturnReady p s t base) (n : Nat) (fit : n < 13) :
    let i : Fin 50 := ⟨35 + n, by omega⟩
    BodyReplay base (link s) (restored s t (restoreBase base) n)
      [event base i (spillSlot s n)] (restored s t (restoreBase base) (n + 1)) := by
  intro i
  let before := restored s t (restoreBase base) n
  let after := put before .nextPC (restorePC (restoreBase base) (n + 1))
  obtain ⟨off, width, opcode⟩ := restore_opcode n fit i rfl
  have pc : sitePC base i = restorePC (restoreBase base) n := by
    unfold sitePC
    rw [off, restore_address]
  have next : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = restorePC (restoreBase base) (n + 1) := by
    rw [pc, width, restore_address, restore_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have ra : t.regs.get? .PC = some (restorePC (restoreBase base) 0) := by
    rw [restore_address]
    exact ready.pc
  have atPC : before.regs.get? .PC = some (sitePC base i) := pc.symm ▸ restored_pc ra n
  have sp : before.regs.get? .x2 = some (stack s).base := (restored_keep s t (restoreBase base) n .x2 (.inl rfl)).trans ready.sp
  have afterSP : after.regs.get? .x2 = some (stack s).base := (read_put_other _ .nextPC .x2 _ (by decide)).trans sp
  have source : (rX_bits (.Regidx 2)).run after = .ok (stack s).base after := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read after .x2 _ afterSP]
  have valid := restore_frame ready.frame base n
  have afterFrame := valid.put .nextPC (restorePC (restoreBase base) (n + 1)) rfl
  have imm : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega
  have addr : (stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 = spillSlot s n := by rw [imm]; rfl
  obtain ⟨span, aligned⟩ := spill_slot entry n fit
  have load := load_saved_word entry afterFrame (.Regidx 2) _ source (addr.symm ▸ span) (addr.symm ▸ aligned)
  have old : stackCells p s after := by
    intro a own
    have mem : after.mem = t.mem := restored_mem s t (restoreBase base) n
    rw [mem]
    exact ready.spilled a own
  have read := saved_word entry old n fit
  rw [addr, read] at load
  have effect := Discv5.Bucket.RISCV64.execute_stack_load _ _ _ load (restore_write after n (snapshot s n) fit)
  have native : (executeScalar (siteAt i).scalar).run (prepared base i before) =
      .ok (.Retire_Success ()) (restoreValue after n (snapshot s n)) := by
    rw [opcode, prepared, next]
    exact effect
  have npc : (restoreValue after n (snapshot s n)).regs.get? .nextPC = some (restorePC (restoreBase base) (n + 1)) := by
    unfold restoreValue
    rw [read_put_other _ _ _ _ (restore_npc n)]
    exact read_put _ _ _
  have step := step_with_entry entry valid (site_mem i) atPC native npc
  have address : effectiveAddress before (siteAt i) = spillSlot s n := by
    unfold effectiveAddress
    rw [opcode]
    change (before.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
    rw [sp]
    exact addr
  change BodyReplay base (link s) before [observed before (sitePC base i) (siteAt i)] _ at step
  simpa only [observed, event, address] using step

def restoreTrace (s : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Discv5.Bucket.RISCV64.Access
  | 0, _ => []
  | n + 1, fit => restoreTrace s base n (by omega) ++ [event base ⟨35 + n, by omega⟩ (spillSlot s n)]

theorem restore_path {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (ready : ReturnReady p s t base) (n : Nat) (fit : n ≤ 13) :
    BodyReplay base (link s) t (restoreTrace s base n fit) (restored s t (restoreBase base) n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (restore_one entry ready n (by omega))

private theorem saved_register_view (s : Machine) (i : Nat) (fit : i < 13) :
    savedGpr s i = (s.regs.get? (destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by
    cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

private theorem saved_register_update (s : Machine) (i j : Nat) (v : Address) (fi : i < 13) (fj : j < 13) :
    savedGpr (restoreValue s i v) j = (if j = i then some v else savedGpr s j) := by
  by_cases hit : j = i
  · subst j
    rw [if_pos rfl, saved_register_view _ i fi, restoreValue, read_put]
    simp
  · rw [if_neg hit, saved_register_view _ j fj, saved_register_view _ j fj, restoreValue, read_put_other]
    have unique : ∀ i j : Fin 13, destination i = destination j → i = j := by decide
    exact fun equal => hit (congrArg Fin.val (unique ⟨j, fj⟩ ⟨i, fi⟩ equal))

theorem restoration_abi {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n i : Nat) (limit : n ≤ 13) (hit : i < n) :
    savedGpr (restored s t (restoreBase base) n) i = savedGpr s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold restored
    rw [saved_put .PC _ _ (.inl rfl), saved_register_update _ _ _ _ (by omega) (by omega)]
    by_cases last : i = n
    · rw [if_pos last, ← last]
      obtain ⟨v, known⟩ := entry.saved i (by omega)
      simp [Discv5.Bucket.RISCV64.snapshot, known]
    · rw [if_neg last, saved_put .nextPC _ _ (.inr (.inl rfl))]
      exact ih (by omega) (by omega)

end Discv5.SendPacket.RISCV64
