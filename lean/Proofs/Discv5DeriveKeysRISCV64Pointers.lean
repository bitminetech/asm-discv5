import Proofs.Discv5DeriveKeysRISCV64HashReturn

namespace Discv5.DeriveKeys.RISCV64

open Crypto.HMACSHA256 (Routine)
open Crypto.RISCV64 (CPU Access Addr Reg codeEnd reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def pointerFree (d : Option Reg) : Bool :=
  d != some 3#5 && d != some 4#5

def ptrs : Op → Bool
  | .scalar i => pointerFree i.op.destination
  | .sub d .. | .lui d .. | .jal d .. => pointerFree (some d)

def localSafe (r : Routine) (j : Nat) : Bool :=
  ((decodeAt r j).map ptrs).getD true

/-- A local branch must enter a safe instruction boundary. A halfword
   inside a 32-bit instruction can decode to a write to gp or tp. -/
def localOK (delta : Addr) (r : Routine) : Bool :=
  let j := (delta - BitVec.ofInt 64 r.offset).toNat
  decide (r.image.size ≤ j) || localSafe r j

def shaOK (delta : Addr) : Bool :=
  ((Crypto.RISCV64.decodeAt (delta - (-2912 : Addr)).toNat).map
    (fun i => pointerFree i.op.destination)).getD true

def secure (delta : Addr) : Bool :=
  localBodies.all (localOK delta) && shaOK delta

def SafeEvent (base : Addr) (event : List Access) : Prop :=
  ∀ pc width, Access.fetch pc width ∈ event → secure (pc - base) = true

theorem scalar_reg {i : Crypto.RISCV64.Instruction} (s : CPU)
    (safe : pointerFree i.op.destination = true) {r : Reg} (reserved : r = 3#5 ∨ r = 4#5) :
    (i.step s).reg r = s.reg r := by
  apply i.reg_unchanged
  simp [pointerFree] at safe
  rcases reserved with rfl | rfl
  · exact safe.1
  · exact safe.2

theorem local_reg (op : Op) (s : CPU) (safe : ptrs op = true)
    {r : Reg} (reserved : r = 3#5 ∨ r = 4#5) : (op.step s).reg r = s.reg r := by
  have update (t : CPU) (dst : Reg) (value : Addr) (ok : pointerFree (some dst) = true) :
      (t.put dst value).reg r = t.reg r := by
    simp [pointerFree] at ok
    rw [reg_put]
    rcases reserved with rfl | rfl
    · rw [if_neg (by decide), if_neg (Ne.symm ok.1)]
    · rw [if_neg (by decide), if_neg (Ne.symm ok.2)]
  cases op with
  | scalar i => exact scalar_reg s safe reserved
  | sub d x y c => exact (update _ d _ safe).trans (reg_advance s (if c then 2 else 4) r)
  | lui d imm => exact (update _ d _ safe).trans (reg_advance s 4 r)
  | jal d rel => exact update s d (s.pc + 4#64) safe

theorem local_fetched {r : Routine} {s : CPU} {base : Addr} {op : Op}
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (safe : localOK (s.pc - base) r = true) : ptrs op = true := by
  have delta : s.pc - base - BitVec.ofInt 64 r.offset = s.pc - routineAddress base r := by
    unfold routineAddress
    bv_omega
  simp only [localOK, delta, Bool.or_eq_true, decide_eq_true_eq] at safe
  simp only [Routine.fetch, Bind.bind, Option.bind_eq_some_iff] at fetched
  obtain ⟨_, inside, i, dec, _, _, _, _, same⟩ := fetched
  have bound : (s.pc - routineAddress base r).toNat < r.image.size := by
    by_contra outside
    simp only [guard, if_neg outside] at inside
    contradiction
  have eq : i = op := Option.some.inj same
  subst i
  have ok := safe.resolve_left (Nat.not_le_of_lt bound)
  simpa only [localSafe, dec, Option.map_some, Option.getD_some] using ok

theorem from_checked {s v : CPU} {b : Addr} {event ret}
    (checked : Crypto.RISCV64.checkedStep b s = some (v, event, ret)) :
    ∃ i, Crypto.RISCV64.fetched b s = some i ∧ i.step s = v := by
  unfold Crypto.RISCV64.checkedStep at checked
  cases dec : Crypto.RISCV64.fetched b s with
  | none => simp only [dec, reduceCtorEq] at checked
  | some i =>
    simp only [dec] at checked
    split at checked
    · exact ⟨i, rfl, congrArg Prod.fst (Option.some.inj checked)⟩
    · contradiction

theorem sha_checked {s v : CPU} {base : Addr} {event ret}
    (checked : Crypto.RISCV64.checkedStep (shaAddress base) s = some (v, event, ret))
    (code : ShaCode (shaAddress base) s.mem) :
    ∃ i, Crypto.RISCV64.decodeAt (s.pc - shaAddress base).toNat = some i ∧ i.step s = v := by
  obtain ⟨i, fetch, next⟩ := from_checked checked
  exact ⟨i, (Crypto.RISCV64.fetch_loaded _ _ code.loaded).symm.trans fetch, next⟩

theorem sha_reg {s v : CPU} {base : Addr} {event ret}
    (checked : Crypto.RISCV64.checkedStep (shaAddress base) s = some (v, event, ret))
    (code : ShaCode (shaAddress base) s.mem) (safe : shaOK (s.pc - base) = true)
    {r : Reg} (reserved : r = 3#5 ∨ r = 4#5) : v.reg r = s.reg r := by
  obtain ⟨i, dec, rfl⟩ := sha_checked checked code
  have delta : s.pc - base - (-2912 : Addr) = s.pc - shaAddress base := by
    change _ = s.pc - (base + (-2912 : Addr))
    bv_omega
  unfold shaOK at safe
  rw [delta, dec] at safe
  exact scalar_reg s safe reserved

theorem step_reg {s v : CPU} {base : Addr} {event : List Access}
    (step : ProgramStep base s event v) (code : ShaCode (shaAddress base) s.mem)
    (ok : SafeEvent base event) {r : Reg} (reserved : r = 3#5 ∨ r = 4#5) :
    v.reg r = s.reg r := by
  obtain ⟨width, data, ev⟩ := step.fetch_event
  have safe := ok s.pc width (by rw [ev]; exact List.mem_cons_self ..)
  simp only [secure, Bool.and_eq_true] at safe
  cases step with
  | hmac linked fetched _ =>
    exact local_reg _ _ (local_fetched fetched (List.all_eq_true.mp safe.1 _ linked)) reserved
  | sha checked => exact sha_reg checked code safe.2 reserved

theorem run_reg {s v : CPU} {base : Addr} {events}
    (run : ProgramExecution base s events v) (code : ShaCode (shaAddress base) s.mem)
    (ok : ∀ event ∈ events, SafeEvent base event) {r : Reg} (reserved : r = 3#5 ∨ r = 4#5) :
    v.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    have one := step_reg step code (ok _ (List.mem_cons_self ..)) reserved
    exact (ih (code.preserved_by_execution (.cons step (.nil _)))
      (fun _ h => ok _ (List.mem_cons_of_mem _ h))).trans one

end Discv5.DeriveKeys.RISCV64
