import ImportedProofs.Discv5ENRDecode.RISCV64.Return
import ImportedProofs.Discv5ENRDecode.RISCV64.Capacity

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_canRead writeWords_outside)

variable {linked : LinkedImage} {s t : CPU}

structure GuardAccess (linked : LinkedImage) (s : CPU) : Prop where
  pc : s.pc = linkedAddress linked
  resident : Resident linked s
  writes : FrameAccess s s.mem .write
  reads : FrameAccess s s.mem .read
  header : (Access.read (s.reg 11) .double).permitted s.mem = true
  separate : ∀ i : Fin 8, 104 ≤ (s.reg 11 + BitVec.ofNat 64 i.val - frameBase s).toNat
  aligned : (s.reg 1).toNat % 2 = 0

def capacity (s : CPU) := s.mem.read64 (s.reg 11)
def guarded (linked : LinkedImage) (s : CPU) := checked linked (staged linked s)
def guardEvents (linked : LinkedImage) (s : CPU) :=
  ((Block.at0.trace linked s ++ Block.at2.trace linked (entered s)) ++
    Block.at28.trace linked (saved s 13)) ++ Block.at36.trace linked (staged linked s)

theorem saved_read {a : Addr} (read : (Access.read a .double).permitted s.mem = true) :
    (Access.read a .double).permitted (saveMemory s) = true := by
  simp only [Access.permitted, Bool.and_eq_true] at read ⊢
  exact ⟨read.1, writeWords_canRead _ _ _ _ _ _ read.2⟩

theorem GuardAccess.header_equal (h : GuardAccess linked s) :
    (saveMemory s).read64 (s.reg 11) = capacity s :=
  read64_eq_of_cells _ fun i => writeWords_outside _ _ _ 13 _ (h.separate i)

structure Guarded (linked : LinkedImage) (s a : CPU) : Prop where
  path : LocalRun linked s 22 (guardEvents linked s) a
  resident : Resident linked a
  pc : a.pc = if capacity s < 10240#64 then linkedAddress linked + 1006#64
    else linkedAddress linked + 48#64
  frame : ExitFrame s a
  record : a.reg 9 = s.reg 10
  scratch : a.reg 18 = s.reg 11
  output : a.reg 19 = s.reg 12
  status : a.reg 10 = 1
  memory : a.mem = saveMemory s

theorem GuardAccess.run (h : GuardAccess linked s) : Guarded linked s (guarded linked s) := by
  have first := enter h.resident h.pc
  have second := save h.resident h.pc h.writes
  have third := stage second.loaded h.pc
  obtain ⟨pc, sp, input, scratch, output, status, mem⟩ := stage_shape linked s
  have load : (Access.read ((staged linked s).reg 18) .double).permitted (staged linked s).mem = true := by
    rw [scratch, mem]
    exact saved_read h.header
  have last := check_size third.loaded (by rw [pc, h.pc]) load
  obtain ⟨branch, stack, input', scratch', output', status', mem'⟩ := checked_shape linked (staged linked s)
  have final_mem : (guarded linked s).mem = saveMemory s := mem'.trans mem
  refine ⟨((first.run.thenRun second.run).thenRun third.run).thenRun last.run, last.loaded, branch.trans ?_,
    ⟨stack.trans sp, ?_, ?_⟩, input'.trans input, scratch'.trans scratch, output'.trans output,
    status'.trans status, final_mem⟩
  · rw [mem, scratch, h.header_equal, pc, h.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [final_mem]
    exact saved_intact s
  · rw [final_mem]
    exact fun i hi => saved_read (h.reads i hi)

theorem guard_trace (linked : LinkedImage) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (scratch : s.reg 11 = t.reg 11) : guardEvents linked s = guardEvents linked t := by
  unfold guardEvents
  rw [save_trace linked pc sp, stage_trace linked pc]
  obtain ⟨a, _, _, b, _⟩ := stage_shape linked s
  obtain ⟨c, _, _, d, _⟩ := stage_shape linked t
  rw [check_trace linked (a.trans (by rw [pc, c])) (b.trans (scratch.trans d.symm))]


def smallEvents (linked : LinkedImage) (s : CPU) :=
  guardEvents linked s ++ returnEvents linked (guarded linked s)

def smallResult (linked : LinkedImage) (s : CPU) := returned linked (guarded linked s)

theorem short_return (h : GuardAccess linked s) (small : capacity s < 10240#64) :
    LocalRun linked s 37 (smallEvents linked s) (smallResult linked s) ∧
    ABIReturn s (guarded linked s) (smallResult linked s) ∧
    (smallResult linked s).reg 10 = 1 ∧ (smallResult linked s).mem = saveMemory s := by
  have start := h.run
  have pc := start.pc.trans (if_pos small)
  have done := return_shape linked start.frame h.aligned
  exact ⟨start.path.thenRun (return_run start.resident pc start.frame), done,
    done.status.trans start.status, done.memory.trans start.memory⟩

theorem short_trace (a : GuardAccess linked s) (b : GuardAccess linked t) (sp : s.reg 2 = t.reg 2)
    (scratch : s.reg 11 = t.reg 11) (size : capacity s = capacity t) :
    smallEvents linked s = smallEvents linked t := by
  have pc : (guarded linked s).pc = (guarded linked t).pc := by rw [a.run.pc, b.run.pc, size]
  have stack : (guarded linked s).reg 2 = (guarded linked t).reg 2 := by
    rw [a.run.frame.stack, b.run.frame.stack, frameBase, frameBase, sp]
  unfold smallEvents
  rw [guard_trace linked (a.pc.trans b.pc.symm) sp scratch, return_trace linked pc stack]

end Discv5.ENRDecode.RISCV64
