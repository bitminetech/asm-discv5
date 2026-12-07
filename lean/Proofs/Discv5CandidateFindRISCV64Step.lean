import Proofs.Discv5CandidateFindRISCV64SpillPath
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement advance advanceData put_replace)

abbrev Index := Fin 48

def sitePC (base : Address) (i : Index) : Address := base + BitVec.ofNat 64 (siteAt i).offset
def fallPC (base : Address) (i : Index) : Address := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width
def callerEvent (base : Address) (i : Index) (a : Address := 0) : Event :=
  .caller (observe (sitePC base i) (siteAt i) a)

theorem fall_eq (base : Address) (i j : Index)
    (h : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    fallPC base i = sitePC base j := by
  simp only [fallPC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem jump_eq (base : Address) (i j : Index) (delta : Address)
    (h : BitVec.ofNat 64 (siteAt i).offset + delta = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + delta = sitePC base j := by simp only [sitePC, BitVec.add_assoc, h]

theorem site_even {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (i : Index) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  obtain ⟨even, _, fits⟩ := geometry (site_mem i)
  have valid := entry.callerValid
  have align := entry.alignment
  change base.toNat + 112 ≤ 2^64 at valid
  apply halfword_aligned_of_toNat
  simp only [sitePC, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (siteAt i).offset < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (siteAt i).offset < 2^64)]
  omega

theorem advance_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (next : Address) :
    Frame p s (advance t next) := (frame.put .nextPC next rfl).put .PC next rfl

theorem advance_data_frame {p : Placement} {s t : Machine} (frame : Frame p s t)
    (next : Address) (dst : Register) (value : RegisterType dst) (writable : volatile dst = true) :
    Frame p s (advanceData t next dst value) := (((frame.put .nextPC next rfl).put dst value writable).put .PC next rfl)

structure Cursor (p : Placement) (initial : Machine) (base : Address) (i : Index) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base i)
  frame : Frame p initial s
  stackReg : s.regs.get? .x2 = some (stack initial).base
  spills : s.mem = (spillMemory p initial 13).mem

theorem Cursor.written {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (start : Cursor p initial base i s) (dst : Register) (value : RegisterType dst)
    (canWrite : volatile dst = true) (notNext : .nextPC ≠ dst) (notSp : dst ≠ .x2)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (address : Address) (observedAt : effectiveAddress s (siteAt i) = address)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (sitePC base j)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (sitePC base j)) dst value)) :
    let t := advanceData s (sitePC base j) dst value
    Replay base (link initial) s [callerEvent base i address] t ∧ Cursor p initial base j t := by
  have native := retire_at entry start.frame (site_mem i) start.pc
    (show (executeScalar (siteAt i).scalar).run (put s .nextPC (fallPC base i)) = _ from by
      rw [fall_eq base i j adjacent]; exact effect)
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  refine ⟨?_, read_put _ _ _, advance_data_frame start.frame _ dst value canWrite, ?_, start.spills⟩
  · simpa only [callerEvent, sitePC, observed, observedAt] using native
  · unfold advanceData
    rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ dst .x2 _ (Ne.symm notSp),
      read_put_other _ .nextPC .x2 _ (by decide), start.stackReg]

theorem Cursor.branch {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : Entry p initial base) (start : Cursor p initial base i s)
    (observedAt : effectiveAddress s (siteAt i) = 0)
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (fallPC base i)) =
      .ok (.Retire_Success ()) (put s .nextPC (sitePC base j))) :
    let t := advance s (sitePC base j)
    Replay base (link initial) s [callerEvent base i] t ∧ Cursor p initial base j t := by
  have native := retire_at entry start.frame (site_mem i) start.pc effect (read_put _ _ _)
  refine ⟨?_, read_put _ _ _, advance_frame start.frame _, ?_, start.spills⟩
  · simpa only [callerEvent, sitePC, observed, observedAt] using native
  · unfold advance
    rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide), start.stackReg]

theorem prepared_read {s : Machine} {r : Register} {v : RegisterType r} (pc : Address) (other : r ≠ .nextPC)
    (known : s.regs.get? r = some v) :
    (put s .nextPC pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ other).trans known

theorem written_read {s : Machine} {r dst : Register} {v : RegisterType r}
    (pc : Address) (value : RegisterType dst) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC)
    (separate : r ≠ dst) (known : s.regs.get? r = some v) :
    (advanceData s pc dst value).regs.get? r = some v :=
  (read_put_other _ _ _ _ notPC).trans ((read_put_other _ _ _ _ separate).trans (prepared_read pc notNext known))

theorem written_value {s : Machine} {r : Register} (pc : Address) (value : RegisterType r) (notPC : r ≠ .PC) :
    (advanceData s pc r value).regs.get? r = some value :=
  (read_put_other _ _ _ _ notPC).trans (read_put _ _ _)

theorem advanced_read {s : Machine} {r : Register} {v : RegisterType r}
    (pc : Address) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (known : s.regs.get? r = some v) :
    (advance s pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ notPC).trans (prepared_read pc notNext known)

end Discv5.CandidateFind.RISCV64
