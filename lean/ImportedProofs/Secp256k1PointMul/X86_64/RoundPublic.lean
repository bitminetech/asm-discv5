import ImportedProofs.Secp256k1PointMul.X86_64.Round
import ImportedProofs.Secp256k1PointAdd.X86_64.Public
import ImportedProofs.Secp256k1PointDouble.X86_64.Public

namespace Discv5.Imported.Secp256k1PointMul.X86_64

set_option maxRecDepth 16000
set_option maxHeartbeats 220000

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  source : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  scalar : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  destination : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem SamePublic.core {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    coreSP a.cpu = coreSP b.cpu := by rw [coreSP, coreSP, same.stack]

private theorem SamePublic.localBase {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (slot : Local) : (localRegion a.cpu slot).base = (localRegion b.cpu slot).base := by
  rw [local_base, local_base, same.core]

private theorem SamePublic.childSP {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (childLink a.cpu).base = (childLink b.cpu).base := by rw [child_link_base, child_link_base, same.core]

theorem double_front_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    callFrontEvents doubleArguments doubleJump s = callFrontEvents doubleArguments doubleJump t := by
  have regsS := double_regs s liveS
  have regsT := double_regs t liveT
  have endS : (execute doubleArguments s).ms = none := by rw [regsS]; exact liveS
  have endT : (execute doubleArguments t).ms = none := by rw [regsT]; exact liveT
  have args := fragment_public double_arguments pc endS endT (by intro i; fin_cases i <;> rfl)
  unfold callFrontEvents
  rw [args, regsS, regsT]
  simp (config := {decide := true}) [pc, sp, Regs.get_set_ne]

theorem add_front_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    callFrontEvents addArguments addJump s = callFrontEvents addArguments addJump t := by
  have regsS := add_regs s liveS
  have regsT := add_regs t liveT
  have endS : (execute addArguments s).ms = none := by rw [regsS]; exact liveS
  have endT : (execute addArguments t).ms = none := by rw [regsT]; exact liveT
  have args := fragment_public add_arguments pc endS endT (by intro i; fin_cases i <;> rfl)
  unfold callFrontEvents
  rw [args, regsS, regsT]
  simp (config := {decide := true}) [pc, sp, Regs.get_set_ne]

private theorem DoubleTrace.public {base : Val} {a b : Invocation base} {s t x y : Cpu} {ea eb : List Event}
    (left : DoubleTrace a s x ea) (right : DoubleTrace b t y eb) (same : SamePublic a b)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    ea = eb := by
  obtain ⟨cs, rs, es, stepS, rfl⟩ := left.path
  obtain ⟨ct, rt, et, stepT, rfl⟩ := right.path
  have sameChild : Secp256k1PointDouble.X86_64.SamePublic (doubleInvocation rs) (doubleInvocation rt) :=
    ⟨rs.stack.trans (same.childSP.trans rt.stack.symm),
      rs.first.trans ((same.localBase _).trans rt.first.symm),
      rs.output.trans ((same.localBase _).trans rt.output.symm), rs.continuation.trans rt.continuation.symm⟩
  exact congrArg₂ List.append (double_front_public pc stack liveS liveT)
    (Secp256k1PointDouble.X86_64.SerialEffect.public_trace stepS sameChild stepT)

private theorem AddTrace.public {base : Val} {a b : Invocation base} {s t x y : Cpu} {ea eb : List Event}
    (left : AddTrace a s x ea) (right : AddTrace b t y eb) (same : SamePublic a b)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    ea = eb := by
  obtain ⟨cs, rs, es, stepS, rfl⟩ := left.path
  obtain ⟨ct, rt, et, stepT, rfl⟩ := right.path
  have sameChild : Secp256k1PointAdd.X86_64.SamePublic (addInvocation rs) (addInvocation rt) :=
    ⟨rs.stack.trans (same.childSP.trans rt.stack.symm),
      fun i => (rs.argument i).trans ((same.localBase _).trans (rt.argument i).symm),
      rs.output.trans ((same.localBase _).trans rt.output.symm), rs.continuation.trans rt.continuation.symm⟩
  exact congrArg₂ List.append (add_front_public pc stack liveS liveT)
    (Secp256k1PointAdd.X86_64.SerialEffect.public_trace stepS sameChild stepT)

private theorem latch_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute roundLatchCode s).ms = none) (liveT : (execute roundLatchCode t).ms = none) :
    wrapperEvents roundLatchCode s = wrapperEvents roundLatchCode t := by
  apply fragment_public round_latch_decodes pc liveS liveT
  intro i
  have bound := i.isLt
  change i.val < 2 at bound
  have choices : i.val = 0 ∨ i.val = 1 := by omega
  rcases choices with h | h
  · rw [show i = ⟨0, by decide⟩ from Fin.ext h]
    rfl
  · rw [show i = ⟨1, by decide⟩ from Fin.ext h]
    rfl

attribute [local irreducible] selectPrefix selectEvents wrapperEvents in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 450000 in
theorem RoundTrace.public {base : Val} {a b : Invocation base} {s t : Cpu} {i : Fin 256}
    {ea eb : List Event} (left : RoundTrace a s i ea) (right : RoundTrace b t i eb) (same : SamePublic a b)
    (x : RoundState a s (i.val + 1)) (y : RoundState b t (i.val + 1)) : ea = eb := by
  obtain ⟨dS, aS, edS, eaS, dblS, addS, dpcS, dspS, dliveS, apcS, aindexS, ascalarS, aliveS,
    selS, mspS, lpcS, _, lliveS, eventsS⟩ := left.path
  obtain ⟨dT, aT, edT, eaT, dblT, addT, dpcT, dspT, dliveT, apcT, aindexT, ascalarT, aliveT,
    selT, mspT, lpcT, _, lliveT, eventsT⟩ := right.path
  have callsD := dblS.public dblT same (x.pc.trans y.pc.symm)
    (x.active.trans (same.core.trans y.active.symm)) x.live y.live
  have callsA := addS.public addT same (dpcS.trans dpcT.symm)
    (dspS.trans (same.core.trans dspT.symm)) dliveS dliveT
  have mask := mask_public i (apcS.trans apcT.symm) aliveS aliveT selS.live selT.live aindexS aindexT
    (ascalarS.trans (same.scalar.trans ascalarT.symm))
  have selection := selection_public selS selT (mspS.trans (same.core.trans mspT.symm)) 12 (by decide)
  let pickedS := selectPrefix (execute maskCode aS) 12
  let pickedT := selectPrefix (execute maskCode aT) 12
  have latch := latch_public (s := pickedS) (t := pickedT)
    (lpcS.trans lpcT.symm) lliveS lliveT
  exact eventsS.trans ((congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append callsD callsA) mask) selection)
    latch).trans eventsT.symm)

end Discv5.Imported.Secp256k1PointMul.X86_64
