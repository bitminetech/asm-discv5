import ImportedProofs.Discv5ENRDecode.RISCV64.Blocks
import ImportedProofs.Discv5ReseedRISCV64.Prepare

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)

variable {linked : LinkedImage} {s t u : CPU} {op : LocalOp} {site : Site}
  {front tail : List Site} {code : Code} {obs events : List Access} {n k : Nat}

theorem VirtualLocalAt.fixed (atSite : VirtualLocalAt linked (linkedAddress linked) s site op)
    (p : Addr) (fixed : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | common inner => exact inner.protected_cell s p (List.all_eq_true.mpr atSite.data) fixed
  | half | ori => rfl

theorem Resident.next (h : Resident linked s)
    (atSite : VirtualLocalAt linked (linkedAddress linked) s site op) :
    Resident linked (op.step s) := by
  refine ⟨?_, (sameExec (op.permissions s) _ _).trans h.executable⟩
  intro i fit
  have avail : i < fetchExtent := by rw [image_extent] at fit; exact fit
  have x := (allPerm_true_iff _ (·.x) _ _).mp h.executable i avail
  exact (read8_of_cell _ (atSite.fixed (linkedAddress linked + BitVec.ofNat 64 i) (by rw [x]; simp))).trans (h.loaded i fit)

theorem LogicalLocalPath.trace_append
    (path : LogicalLocalPath linked (linkedAddress linked) s front t) :
    wrapperObservations s (front ++ tail) =
      wrapperObservations s front ++ wrapperObservations t tail := by
  induction path with
  | nil => rfl
  | cons atSite _ ih =>
    simp only [List.cons_append, wrapperObservations, atSite.projection, ih, List.append_assoc]

def LocalRun (linked : LinkedImage) (s : CPU) (n : Nat) (obs : List Access) (t : CPU) : Prop :=
  ∃ rows, LogicalLocalPath linked (linkedAddress linked) s rows t ∧ rows.length = n ∧
    wrapperObservations s rows = obs

theorem LocalRun.thenRun (left : LocalRun linked s n obs t) (right : LocalRun linked t k events u) :
    LocalRun linked s (n+k) (obs ++ events) u := by
  obtain ⟨rows, path, len, seen⟩ := left
  obtain ⟨rows', path', len', seen'⟩ := right
  exact ⟨_, path.append path', by rw [List.length_append, len, len'],
    by rw [path.trace_append, seen, seen']⟩

def runCode (s : CPU) : Code → CPU
  | [] => s
  | (_, op) :: rest => runCode (op.step s) rest

def codeEvents (s : CPU) : Code → List Access
  | [] => []
  | (_, op) :: rest => fetchGranules s.pc op.width ++ op.operands s ++ codeEvents (op.step s) rest

def Enabled (linked : LinkedImage) (s : CPU) : Code → Prop
  | [] => True
  | (pc, op) :: rest =>
    s.pc = linkedAddress linked + BitVec.ofNat 64 pc ∧ op.halfRead s ∧
      (∀ a ∈ op.operands s, a.permitted s.mem = true) ∧ Enabled linked (op.step s) rest

theorem Enabled.replay (h : Enabled linked s code) (image : Resident linked s)
    (listed : ∀ x ∈ code, x ∈ program linked) :
    LocalRun linked s code.length (codeEvents s code) (runCode s code) ∧ Resident linked (runCode s code) := by
  induction code generalizing s with
  | nil => exact ⟨⟨[], .nil _, rfl, rfl⟩, image⟩
  | cons row rest ih =>
    rcases row with ⟨off, op⟩
    obtain ⟨pc, half, allowed, later⟩ := h
    obtain ⟨site, atSite⟩ := image.step (listed (off, op) List.mem_cons_self) pc allowed half
    obtain ⟨⟨rows, path, count, seen⟩, last⟩ :=
      ih later (image.next atSite) fun x hx => listed x (List.mem_cons_of_mem _ hx)
    exact ⟨⟨_, .cons atSite path, by rw [List.length_cons, count, List.length_cons],
      by simp only [wrapperObservations, atSite.projection, codeEvents, seen, atSite.width]⟩, last⟩

theorem Block.replay (b : Block) (image : Resident linked s) (ready : Enabled linked s (b.code linked)) :
    LocalRun linked s (b.code linked).length (codeEvents s (b.code linked)) (runCode s (b.code linked)) ∧
    Resident linked (runCode s (b.code linked)) :=
  ready.replay image fun _ => b.in_program linked

end Discv5.ENRDecode.RISCV64
