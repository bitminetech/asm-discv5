import ImportedProofs.Secp256k1Verify.X86_64.PointMulAdmission
import ImportedProofs.Secp256k1PointMul.X86_64.Callable
import ImportedProofs.Secp256k1LiftX.X86_64.CallReplay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1PointMul.X86_64 (Invocation CallableResult CallableTrace callable instructionCount scopeAt)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority restrict_authority_within)
open Discv5.Imported.Secp256k1LiftX.X86_64 (weaken_replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private theorem scalar_replay {s u out : Cpu} {a : Authority} {trace : List Event}
    (run : LinkedReplay (Secp256k1PointMul.X86_64.familyAt (scalarBase s)) a u trace out) :
    LinkedReplay (family s.rip) a u trace out := by
  induction run with
  | nil => exact .nil _
  | @step _ _ part _ _ _ live found form observed permitted _ ih =>
    exact LinkedReplay.step (family := family s.rip) (r := .scalar part) live found form observed permitted ih

attribute [local irreducible] Site.calledState Site.preparedState

theorem Entry.point_mul_child {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (site : Site) (kind : site.child = .scalar) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 site.argumentOffset)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (imageAligned : s.rip.toNat % 8 = 0) (values : ScalarPointValues (scalarBase s) (site.calledState u)) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a u events out ∧
      out.rip = s.rip + BitVec.ofNat 64 (site.offset + 5) ∧ out.regs.get .rsp = u.regs.get .rsp ∧
      events.length = 4 + instructionCount ∧
      ∃ (inv : Invocation (scalarBase s)) (inner : List Event),
        inv.cpu = site.calledState u ∧ CallableResult inv out ∧ CallableTrace inv inner ∧
        events = site.trace u ++ inner := by
  let called := site.calledState u
  have wrapper := h.executable .verify
  obtain ⟨entry, prepared, loc, regs, mem, ok⟩ :=
    h.linked_child_entry site pc live sp (past.keeps_code wrapper (h.code .verify))
  have loc' : called.rip = scalarBase s := by rw [show called.rip = _ from loc, kind]; rfl
  have rsp : called.regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [show called.regs = _ from regs, Regs.get_set_same]
  have calledSP : called.regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [rsp, sp, BitVec.sub_sub]
    rfl
  have kept (r : GPR) (neq : r ≠ .rsp) : called.regs.get r = (site.preparedState u).regs.get r := by
    rw [show called.regs = _ from regs, Regs.get_set_ne _ _ _ _ neq.symm]
  have link : called.mem.readSize .q (called.regs.get .rsp) =
      s.rip + BitVec.ofNat 64 (site.offset + 5) := by
    rw [rsp, show called.mem = _ from mem, read64_write64]
  have g := site.point_mul_regions kind sp prepared calledSP kept
  obtain ⟨inv, state, rights⟩ :=
    h.point_mul_admission site kind (past.append (widen_replay entry)) g loc' ok calledSP link imageAligned values
  obtain ⟨inner, out, run, count, result, trace⟩ := callable inv
  have exactRun : LinkedReplay (Secp256k1PointMul.X86_64.familyAt (scalarBase s))
      (restrictAuthority (scopeAt (scalarBase s) called) a) called inner out := by
    simpa only [rights, state] using run
  have native := scalar_replay (weaken_replay (restrict_authority_within _ _) exactRun)
  have resume := result.returned.pc
  rw [show inv.cpu = called from state, link] at resume
  have restore := result.returned.stack
  rw [show inv.cpu = called from state, rsp, BitVec.sub_add_cancel] at restore
  refine ⟨out, site.trace u ++ inner, (widen_replay entry).append (widen_replay native), resume, restore,
    ?_, ⟨inv, inner, state, result, trace, rfl⟩⟩
  rw [List.length_append, count]
  have countParent (ops : List Instr) (x : Cpu) : (parentTrace ops x).length = ops.length := by
    induction ops generalizing x with
    | nil => rfl
    | cons _ _ ih => simp only [parentTrace, List.length_cons, ih]
  unfold Site.trace
  rw [List.length_append, countParent, List.length_singleton]
  cases site <;> first | rfl | contradiction

end Discv5.Imported.Secp256k1Verify.X86_64
