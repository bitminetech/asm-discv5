import Proofs.Discv5SessionPutRISCV64LocalMemory

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)

def scalarAllowed (ins : instruction) : Bool :=
  match ins with
  | .ITYPE (_, _, .Regidx dst, _) | .RTYPE (_, _, .Regidx dst, _) | .UTYPE (_, .Regidx dst, _) |
    .JAL (_, .Regidx dst) | .JALR (_, _, .Regidx dst) => gprWriteAllowed dst
  | .BTYPE _ => true
  | _ => false

theorem scalar_allowed {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base)
    {ins : instruction} (fit : scalarAllowed ins = true) :
    LocalAction p initial base (Discv5.SessionFind.RISCV64.executeScalar ins) := by
  unfold scalarAllowed at fit
  split at fit
  · exact local_register_action (framed_immediate _ _ _ _ fit) (commuting_immediate _ _ _ _)
  · exact local_register_action (framed_register _ _ _ _ fit) (commuting_register _ _ _ _)
  · exact local_register_action (framed_upper _ _ _ fit) (commuting_upper _ _ _)
  · exact local_jal entry _ _ fit
  · exact local_jalr entry _ _ _ fit
  · exact local_branch entry _ _ _ _
  · contradiction

def findAllowed (ins : instruction) : Bool :=
  match ins with
  | .LOAD (_, .Regidx ptr, .Regidx dst, false, 8) =>
    (ptr == 2#5 || ptr == 19#5 || ptr == 26#5) && gprWriteAllowed dst
  | .STORE (_, _, .Regidx 2, 8) => true
  | _ => scalarAllowed ins

def compareAllowed (ins : instruction) : Bool :=
  match ins with
  | .LOAD (0, .Regidx ptr, .Regidx dst, true, 1) =>
    (ptr == 10#5 || ptr == 11#5) && gprWriteAllowed dst
  | .UTYPE _ => false
  | _ => scalarAllowed ins

theorem find_site_allowed {site : Site} (member : site ∈ Discv5.SessionFind.RISCV64.sites) :
    findAllowed site.scalar = true :=
  List.all_eq_true.mp (by decide +kernel : Discv5.SessionFind.RISCV64.sites.all (findAllowed ∘ (·.scalar)) = true) _ member

theorem compare_site_allowed {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    compareAllowed site.scalar = true :=
  List.all_eq_true.mp (by decide +kernel : Discv5.Model.ByteEqual.RISCV64.sites.all (compareAllowed ∘ (·.scalar)) = true) _ member

theorem compare_scalar_agrees {ins : instruction} (fit : scalarAllowed ins = true)
    (notUpper : ∀ imm dst op, ins ≠ .UTYPE (imm, dst, op)) :
    Discv5.Model.ByteEqual.RISCV64.executeScalar ins = Discv5.SessionFind.RISCV64.executeScalar ins := by
  unfold scalarAllowed at fit
  split at fit
  · rfl
  · rfl
  · exact False.elim (notUpper _ _ _ rfl)
  · rfl
  · rfl
  · rfl
  · contradiction

end Discv5.SessionPut.RISCV64
