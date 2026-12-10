import Proofs.Discv5SessionPutRISCV64Find
import Proofs.Discv5SessionPutRISCV64Branch
import Proofs.Discv5SessionPutRISCV64Data

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind (slotCount slotSize sessionsOffset)
open Discv5.SessionFind.RISCV64 (slotAddress statePointer slotData)

structure SelectionFrame (initial current : Machine) : Prop where
  mem : current.mem = initial.mem
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 →
    r ≠ .x17 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → current.regs.get? r = initial.regs.get? r

theorem SelectionFrame.refl (s : Machine) : SelectionFrame s s :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem SelectionFrame.trans {s t u : Machine} (first : SelectionFrame s t) (second : SelectionFrame t u) :
    SelectionFrame s u := by
  refine ⟨second.mem.trans first.mem, ?_⟩
  intro r a b c d e f g h
  exact (second.kept r a b c d e f g h).trans (first.kept r a b c d e f g h)

theorem SelectionFrame.put {s t : Machine} (frame : SelectionFrame s t) (r : Register)
    (v : RegisterType r) (changed : r = .PC ∨ r = .nextPC ∨ r = .x5 ∨ r = .x6 ∨
      r = .x17 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23) : SelectionFrame s (put t r v) := by
  refine ⟨frame.mem, ?_⟩
  intro a hpc hnext h5 h6 h17 h21 h22 h23
  rw [read_put_other]
  · exact frame.kept a hpc hnext h5 h6 h17 h21 h22 h23
  · intro hit
    subst a
    rcases changed with h | h | h | h | h | h | h | h <;> contradiction

theorem SelectionFrame.write {base : Address} {i j : Index} {s t : Machine} (frame : SelectionFrame s t)
    (r : Register) (v : RegisterType r)
    (changed : r = .x5 ∨ r = .x6 ∨ r = .x17 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23) :
    SelectionFrame s (writeAdvance base i j t r v) :=
  ((frame.put .nextPC _ (.inr (.inl rfl))).put r v (.inr (.inr changed))).put .PC _ (.inl rfl)

theorem SelectionFrame.branch {s t : Machine} (frame : SelectionFrame s t) (dest : Address) :
    SelectionFrame s (jumpTo t dest) :=
  (frame.put .nextPC _ (.inr (.inl rfl))).put .PC _ (.inl rfl)

theorem SelectionFrame.read_word {p : Placement} {s t : Machine}
    (frame : SelectionFrame s t) (addr : Address) :
    mappedBytes (view p t) addr 8 = mappedBytes (view p s) addr 8 := by
  have same : view p t = view p s := by unfold view; rw [frame.mem]
  rw [same]

theorem table_word_aligned {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i : Nat) (fit : i < slotCount) {offset : Nat}
    (ok : offset < slotSize) (align : offset % 8 = 0) :
    (slotAddress (table p initial) i + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have valid := table_valid entry
  change (table p initial).toNat + 28672 ≤ 18446744073709551616 at valid
  change i < 256 at fit
  change offset < 112 at ok
  have slot := slot_nat (table p initial) i fit valid
  have offsetFit : (BitVec.ofNat 64 offset).toNat = offset :=
    Nat.mod_eq_of_lt (show offset < 18446744073709551616 by omega)
  have bound : (slotAddress (table p initial) i).toNat + (BitVec.ofNat 64 offset).toNat < 2 ^ 64 := by
    rw [slot, offsetFit]
    omega
  rw [BitVec.toNat_add_of_lt bound, slot, offsetFit]
  have wordAl := entry.tableAligned
  omega

theorem slot_next (table : Address) (i : Nat) :
    slotAddress table i + 112#64 = slotAddress table (i + 1) := by
  unfold slotAddress
  rw [BitVec.add_assoc]
  change table + (BitVec.ofNat 64 (i * slotSize) + BitVec.ofNat 64 slotSize) = _
  rw [← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]

theorem slot_nonzero {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i : Nat) (fit : i < slotCount) :
    slotAddress (table p initial) i ≠ 0#64 := by
  have valid := table_valid entry
  change (table p initial).toNat + 28672 ≤ 18446744073709551616 at valid
  have start := table_nat entry
  change (table p initial).toNat = (statePointer p initial).toNat + 200112 at start
  intro h
  have zero : (slotAddress (table p initial) i).toNat = 0 := congrArg BitVec.toNat h
  rw [slot_nat (table p initial) i fit valid] at zero
  omega

structure ScanRead (p : Placement) (initial afterFind : Machine) (base : Address)
    (i : Index) (current : Machine) : Prop where
  cursor : Cursor p initial base i current
  quiet : SelectionFrame afterFind current

theorem ScanRead.write {p : Placement} {initial afterFind u : Machine} {base : Address} {i j : Index}
    (current : ScanRead p initial afterFind base i u) (r : Register) (v : RegisterType r)
    (changed : r = .x5 ∨ r = .x6 ∨ r = .x17 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23)
    (next : Cursor p initial base j (writeAdvance base i j u r v)) :
    ScanRead p initial afterFind base j (writeAdvance base i j u r v) :=
  ⟨next, current.quiet.write r v changed⟩

theorem ScanRead.branch {p : Placement} {initial afterFind u : Machine} {base : Address} {i j : Index}
    (current : ScanRead p initial afterFind base i u)
    (next : Cursor p initial base j (jumpTo u (sitePC base j))) :
    ScanRead p initial afterFind base j (jumpTo u (sitePC base j)) :=
  ⟨next, current.quiet.branch _⟩

theorem scan_word {p : Placement} {initial afterFind cur : Machine} {base : Address} {i : Index}
    (found : Found p initial base afterFind) (read : ScanRead p initial afterFind base i cur)
    {a : Address} (loan : Span (tableLoan p initial) a 8) :
    mappedBytes (view p (prepared base i cur)) a 8 = mappedBytes (view p initial) a 8 := by
  have move := read.quiet.put .nextPC (fall base i) (.inr (.inl rfl))
  refine (move.read_word a).trans ?_
  exact Discv5.SessionFind.RISCV64.mappedBytes_equal _ _ _ _
    (fun j hj => found.data _ (.inr (.inr (.inl (loan j hj)))))

end Discv5.SessionPut.RISCV64
