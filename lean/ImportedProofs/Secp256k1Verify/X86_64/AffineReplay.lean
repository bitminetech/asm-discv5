import ImportedProofs.Secp256k1Verify.X86_64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.X86_64.Equal
import ImportedProofs.Secp256k1PointAffine.X86_64.Bounds

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event platformState read64_write64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64
  (WrapperEntry callStack callOutput outputPair xValue yValue zValue returned afterPower afterYDecode
    trace replay_widen restrict_authority_within restricted_scoped restrictAuthority)
open Discv5.Imported.Secp256k1PointAffine.X86_64.Bounds (trace_bound maxSteps)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem affine_serial {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∃ out events, LinkedReplay (Secp256k1PointAffine.X86_64.familyAt s.rip) a s events out ∧
      outputPair s out.mem = Secp256k1PointAffine.affine (xValue s) (yValue s) (zValue s) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      out.ms = none ∧ platformState out = platformState s ∧
      (∀ p, ¬ (callStack s).Contains p → ¬ (callOutput s).Contains p → out.mem.read p = s.mem.read p) ∧
      events.length ≤ maxSteps ∧
      events = trace h.restrict (restricted_scoped (Secp256k1PointAffine.X86_64.scope s) a) := by
  let scope := Secp256k1PointAffine.X86_64.scope s
  let view := h.restrict
  let rights := restricted_scoped scope a
  let stages := view.products rights
  let finish := returned (afterYDecode (afterPower view rights))
  have abi := stages.exit
  have replay : LinkedReplay (Secp256k1PointAffine.X86_64.familyAt s.rip)
      (restrictAuthority scope a) s (trace view rights) finish := stages.exit_replay
  have values : outputPair s finish.mem = Secp256k1PointAffine.affine (xValue s) (yValue s) (zValue s) := by
    change outputPair s (returned (afterYDecode (afterPower view rights))).mem = _
    rw [abi.2]
    exact stages.coordinates
  refine ⟨finish, trace view rights, replay_widen replay (restrict_authority_within scope a), values,
    abi.1.pc, abi.1.stack, abi.1.saved, abi.1.live, replay.keeps_platform, ?_, trace_bound h,rfl⟩
  intro p awayStack awayOutput
  exact replay.keeps_unwritable p (fun write => write.2.elim awayStack awayOutput)

attribute [local irreducible] Site.calledState Site.preparedState

def AffineInnerTrace (u : Cpu) (auth : Authority) (events : List Event) : Prop :=
  ∃ child : WrapperEntry (Site.normalize.calledState u) auth,
    events = Site.normalize.trace u ++
      trace child.restrict (restricted_scoped (Secp256k1PointAffine.X86_64.scope (Site.normalize.calledState u)) auth)

theorem Entry.affine_child {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 Site.normalize.argumentOffset)
    (live : u.ms = none) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (v : AffineValues (Site.normalize.calledState u)) :
    ∃ out events, LinkedReplay (fullFamily s.rip) a u events out ∧
      outputPair (Site.normalize.calledState u) out.mem =
        Secp256k1PointAffine.affine (xValue (Site.normalize.calledState u))
          (yValue (Site.normalize.calledState u)) (zValue (Site.normalize.calledState u)) ∧
      out.rip = s.rip + 0x3db#64 ∧ out.regs.get .rsp = u.regs.get .rsp ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = (Site.normalize.calledState u).regs.get (savedReg i)) ∧
      out.ms = none ∧ platformState out = platformState (Site.normalize.calledState u) ∧
      (∀ p, ¬ (callStack (Site.normalize.calledState u)).Contains p →
        ¬ (callOutput (Site.normalize.calledState u)).Contains p →
        out.mem.read p = (Site.normalize.calledState u).mem.read p) ∧
      events.length ≤ 3 + maxSteps ∧ AffineInnerTrace u a events := by
  let site := Site.normalize
  let called := site.calledState u
  let root := h.executable .verify
  obtain ⟨entry, prepared, loc, regs, mem, ok⟩ :=
    h.linked_child_entry site pc live sp (past.keeps_code root (h.code .verify))
  have loc' : called.rip = s.rip + 0x11a0#64 := loc
  have rsp : called.regs.get .rsp = u.regs.get .rsp - 8#64 := by
    rw [show called.regs = _ from regs, Regs.get_set_same]
  have calledSP : called.regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [rsp, sp, BitVec.sub_sub]
    rfl
  have kept (r : GPR) (neq : r ≠ .rsp) : called.regs.get r = (site.preparedState u).regs.get r := by
    rw [show called.regs = _ from regs, Regs.get_set_ne _ _ _ _ neq.symm]
  have link : called.mem.readSize .q (called.regs.get .rsp) = s.rip + 0x3db#64 := by
    rw [rsp, show called.mem = _ from mem, read64_write64]
    rfl
  have g := point_affine_regions sp prepared calledSP loc' kept
  have child := h.affine_admission (past.append (widen_replay entry)) g loc' calledSP link ok v
  obtain ⟨out, events, replay, result, returnPC, restoreSP, saved, still, platform, frame, bound, traceEq⟩ :=
    affine_serial child
  have relink : LinkedReplay (Secp256k1PointAffine.X86_64.familyAt (s.rip + 0x11a0#64)) a called events out := by
    rw [← loc']
    exact replay
  have restore : out.regs.get .rsp = u.regs.get .rsp := by
    rw [restoreSP, rsp, BitVec.sub_add_cancel]
  refine ⟨out, site.trace u ++ events, (widen_replay entry).append (widen_replay (affine_replay relink)),
    result, returnPC.trans link, restore, saved, still, platform, frame, ?_, ⟨child,congrArg (site.trace u ++ ·) traceEq⟩⟩
  have count (ops : List Instr) (x : Cpu) :
      (Crypto.P256.PointLoad.X86_64.parentTrace ops x).length = ops.length := by
    induction ops generalizing x with
    | nil => rfl
    | cons first rest ih => simp only [Crypto.P256.PointLoad.X86_64.parentTrace, List.length_cons, ih]
  rw [List.length_append]
  apply Nat.add_le_add _ bound
  unfold Site.trace
  rw [List.length_append, count, List.length_singleton]
  decide

end Discv5.Imported.Secp256k1Verify.X86_64
