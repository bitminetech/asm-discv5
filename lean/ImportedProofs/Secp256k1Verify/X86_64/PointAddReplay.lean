import ImportedProofs.Secp256k1Verify.X86_64.PointAddAdmission
import ImportedProofs.Secp256k1PointAdd.X86_64.Functional
import ImportedProofs.Secp256k1LiftX.X86_64.CallReplay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1PointAdd.X86_64 (Invocation SerialEffect execute_serial instructionCount scopeAt)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority restrict_authority_within)
open Discv5.Imported.Secp256k1LiftX.X86_64 (weaken_replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private theorem sum_replay {s u out : Cpu} {a : Authority} {trace : List Event}
    (run : LinkedReplay (Secp256k1PointAdd.X86_64.familyAt (sumBase s)) a u trace out) :
    LinkedReplay (family s.rip) a u trace out := by
  induction run with
  | nil => exact .nil _
  | @step _ _ part _ _ _ live found form observed permitted _ ih =>
    exact LinkedReplay.step (family := family s.rip) (r := .add part) live found form observed permitted ih

attribute [local irreducible] Site.calledState Site.preparedState

theorem Entry.point_add_child {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.sum.argumentOffset)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (imageAligned : s.rip.toNat % 8 = 0) (values : PointAddValues (sumBase s) (Site.sum.calledState u)) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a u events out ∧
      out.rip = s.rip + 0x3c6#64 ∧ out.regs.get .rsp = u.regs.get .rsp ∧
      events.length = 4 + instructionCount ∧
      ∃ (inv : Invocation (sumBase s)) (inner : List Event),
        inv.cpu = Site.sum.calledState u ∧ SerialEffect inv inner out ∧
        events = Site.sum.trace u ++ inner := by
  let site := Site.sum
  let called := site.calledState u
  have wrapper := h.executable .verify
  obtain ⟨entry, prepared, loc, regs, mem, ok⟩ :=
    h.linked_child_entry site pc live sp (past.keeps_code wrapper (h.code .verify))
  have loc' : called.rip = sumBase s := loc
  have rsp : called.regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [show called.regs = _ from regs, Regs.get_set_same]
  have calledSP : called.regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [rsp, sp, BitVec.sub_sub]
    rfl
  have kept (r : GPR) (neq : r ≠ .rsp) : called.regs.get r = (site.preparedState u).regs.get r := by
    rw [show called.regs = _ from regs, Regs.get_set_ne _ _ _ _ neq.symm]
  have link : called.mem.readSize .q (called.regs.get .rsp) =
      s.rip + 0x3c6#64 := by
    rw [rsp, show called.mem = _ from mem, read64_write64]
    rfl
  have g := point_add_regions sp prepared calledSP kept
  obtain ⟨inv, state, rights⟩ :=
    h.point_add_admission (past.append (widen_replay entry)) g loc' ok calledSP link imageAligned values
  obtain ⟨inner, out, result⟩ := execute_serial inv
  have exactRun : LinkedReplay (Secp256k1PointAdd.X86_64.familyAt (sumBase s))
      (restrictAuthority (scopeAt (sumBase s) called) a) called inner out := by
    simpa only [rights, state] using result.run
  have native := sum_replay (weaken_replay (restrict_authority_within _ _) exactRun)
  have resume := result.returned.pc
  rw [show inv.cpu = called from state, link] at resume
  have restore := result.returned.stack
  rw [show inv.cpu = called from state, rsp, BitVec.sub_add_cancel] at restore
  refine ⟨out, site.trace u ++ inner, (widen_replay entry).append (widen_replay native), resume, restore,
    ?_, ⟨inv, inner, state, result, rfl⟩⟩
  rw [List.length_append, result.steps]
  have countParent (ops : List Instr) (x : Cpu) : (parentTrace ops x).length = ops.length := by
    induction ops generalizing x with
    | nil => rfl
    | cons _ _ ih => simp only [parentTrace, List.length_cons, ih]
  unfold Site.trace
  rw [List.length_append, countParent, List.length_singleton]
  rfl

end Discv5.Imported.Secp256k1Verify.X86_64
