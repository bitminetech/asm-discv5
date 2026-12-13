import ImportedProofs.Secp256k1PointMul.X86_64.Callable
import ImportedProofs.Secp256k1PointMul.X86_64.RoundPublic

namespace Discv5.Imported.Secp256k1PointMul.X86_64

set_option maxHeartbeats 350000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModPow.X86_64 (copy_public copy_control)
open Crypto.AES128CTR.X86_64 (caller_enter_public caller_return_public)

private theorem zero_public {s t : Cpu} (offset count : Nat)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents (zeroBlock offset count) s = wrapperEvents (zeroBlock offset count) t ∧
    (execute (zeroBlock offset count) s).rip = (execute (zeroBlock offset count) t).rip ∧
    (execute (zeroBlock offset count) s).regs = s.regs ∧ (execute (zeroBlock offset count) t).regs = t.regs ∧
    (execute (zeroBlock offset count) s).ms = none ∧ (execute (zeroBlock offset count) t).ms = none := by
  induction count with
  | zero => exact ⟨rfl, pc, rfl, rfl, liveS, liveT⟩
  | succ n ih =>
    obtain ⟨prior, nextPC, rs, rt, ls, lt⟩ := ih
    let op := zeroWord (offset + 8*n) (zeroWidth (offset + 8*n))
    let x := execute (zeroBlock offset n) s
    let y := execute (zeroBlock offset n) t
    have traces : wrapperEvents [op] x = wrapperEvents [op] y := by
      simp only [wrapperEvents, show x.rip = y.rip from nextPC]
      unfold op
      rw [zero_accesses, zero_accesses, show x.regs = s.regs from rs, show y.regs = t.regs from rt, sp]
    have xStep := zero_effect x (offset + 8*n) ls
    have yStep := zero_effect y (offset + 8*n) lt
    rw [zeroBlock, events_append, events_append, prior, traces, execute_append, execute_append]
    change _ ∧ (step op x).rip = (step op y).rip ∧ (step op x).regs = s.regs ∧
      (step op y).regs = t.regs ∧ (step op x).ms = none ∧ (step op y).ms = none
    rw [show step op x = _ from xStep, show step op y = _ from yStep]
    exact ⟨rfl, congrArg (· + _) nextPC, rs, rt, ls, lt⟩

private theorem zeroX_public {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (zeroBlock 0 4) s = wrapperEvents (zeroBlock 0 4) t ∧
      (initializedX s).rip = (initializedX t).rip ∧
      (initializedX s).regs = s.regs ∧ (initializedX t).regs = t.regs ∧
      (initializedX s).ms = none ∧ (initializedX t).ms = none :=
  zero_public 0 4 pc sp ls lt

private theorem zeroZ_public {s t : Cpu}
    (pc : (initializedY s).rip = (initializedY t).rip)
    (sp : (initializedY s).regs.get .rsp = (initializedY t).regs.get .rsp)
    (ls : (initializedY s).ms = none) (lt : (initializedY t).ms = none) :
    wrapperEvents (zeroBlock 64 4) (initializedY s) =
        wrapperEvents (zeroBlock 64 4) (initializedY t) ∧
      (initializedZ s).rip = (initializedZ t).rip ∧
      (initializedZ s).ms = none ∧ (initializedZ t).ms = none := by
  obtain ⟨same, next, _, _, left, right⟩ := zero_public 64 4 pc sp ls lt
  exact ⟨same, next, left, right⟩

private theorem counter_public {s t : Cpu}
    (pc : s.rip = t.rip)
    (left : s.ms = none) (right : t.ms = none) :
    wrapperEvents counterCode s = wrapperEvents counterCode t := by
  have liveS : (execute counterCode s).ms = none := by
    rw [counter_effect _ left]
    exact left
  have liveT : (execute counterCode t).ms = none := by
    rw [counter_effect _ right]
    exact right
  apply fragment_public index_decodes pc liveS liveT
  intro i
  rw [show i = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.mp i.isLt)]
  rfl

private theorem initialize_y_control {s : Cpu} (live : (initializedX s).ms = none) :
    Crypto.P256.ModPow.X86_64.CopyControl (initializedX s) (initializedY s) 36#64 :=
  copy_control _ .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4 live (by decide)

attribute [local irreducible] initializedX initializedY initializedZ wrapperEvents in
set_option maxRecDepth 16000 in
theorem initialize_public {base : Val} {a b : Invocation base} {s t : Cpu}
    (left : Captured a s) (right : Captured b t) (same : SamePublic a b) :
    initializeEvents s = initializeEvents t := by
  have sp := left.rsp.trans (same.core.trans right.rsp.symm)
  obtain ⟨sameX, pcX, xS, xT, liveXS, liveXT⟩ :=
    zeroX_public (left.pc.trans right.pc.symm) sp left.live right.live
  have spX : (initializedX s).regs.get .rsp = (initializedX t).regs.get .rsp :=
    (congrArg (Regs.get · .rsp) xS).trans (sp.trans (congrArg (Regs.get · .rsp) xT).symm)
  have r15X : (initializedX s).regs.get .r15 = (initializedX t).regs.get .r15 :=
    (congrArg (Regs.get · .r15) xS).trans ((left.field.trans right.field.symm).trans
      (congrArg (Regs.get · .r15) xT).symm)
  have nonNeg : negMask ∉ oneCode := no_neg_from_check (by decide +kernel)
  have sameY : wrapperEvents oneCode (initializedX s) = wrapperEvents oneCode (initializedX t) := by
    rw [events_ordinary _ _ nonNeg, events_ordinary _ _ nonNeg]
    exact copy_public .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4
      liveXS liveXT (by decide) (by decide) pcX r15X spX
  let yS := initialize_y_control (s := s) liveXS
  let yT := initialize_y_control (s := t) liveXT
  have pcY : (initializedY s).rip = (initializedY t).rip :=
    yS.pc.trans ((congrArg (· + 36#64) pcX).trans yT.pc.symm)
  have spY : (initializedY s).regs.get .rsp = (initializedY t).regs.get .rsp :=
    (yS.regs _ (by decide)).trans (spX.trans (yT.regs _ (by decide)).symm)
  obtain ⟨sameZ, pcZ, liveZS, liveZT⟩ := zeroZ_public pcY spY yS.live yT.live
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append sameX sameY) sameZ)
    (counter_public pcZ liveZS liveZT)

set_option maxRecDepth 16000 in
theorem entry_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    entryEvents a.cpu = entryEvents b.cpu := by
  have samePC := a.pc.trans b.pc.symm
  have stk := caller_enter_public 296#64 7 samePC same.stack a.live b.live
  have frameA := entered_caller_state a.cpu 296#64 7
  have frameB := entered_caller_state b.cpu 296#64 7
  have setupPC : (execute (callerEnter 296#64 7) a.cpu).rip = (execute (callerEnter 296#64 7) b.cpu).rip := by
    rw [caller_enter_execution _ _ _ a.live, caller_enter_execution _ _ _ b.live, frameA.2.1, frameB.2.1, samePC]
  have oa := openedEffect a
  have ob := openedEffect b
  have setupChecked : checkFragment 17 setup = true := by decide +kernel
  have setupTrace := fragment_public setupChecked setupPC
    (show (execute setup (execute (callerEnter 296#64 7) a.cpu)).ms = none from by
      rw [← execute_append]; exact oa.live)
    (show (execute setup (execute (callerEnter 296#64 7) b.cpu)).ms = none from by
      rw [← execute_append]; exact ob.live)
    (by intro i; fin_cases i <;> rfl)
  have headTrace : wrapperEvents openCode a.cpu = wrapperEvents openCode b.cpu := by
    unfold openCode
    rw [events_append, events_append, setupTrace]
    have notNeg : negMask ∉ callerEnter 296#64 7 := no_neg_from_check (by decide +kernel)
    rw [events_ordinary _ _ notNeg, events_ordinary _ _ notNeg]
    exact congrArg (· ++ wrapperEvents setup (execute (callerEnter 296#64 7) b.cpu)) stk
  have captureTrace : wrapperEvents captureCode (execute openCode a.cpu) =
      wrapperEvents captureCode (execute openCode b.cpu) := by
    have nonNeg : negMask ∉ captureCode := no_neg_from_check (by decide +kernel)
    rw [events_ordinary _ _ nonNeg, events_ordinary _ _ nonNeg]
    exact copy_public .rdx .rsp 0 192 (fun i => if i = 0 then 3 else 4) (fun _ => 8) 12
      oa.live ob.live (by decide) (by decide) (oa.pc.trans ob.pc.symm)
      (oa.input.trans (same.source.trans ob.input.symm)) (oa.rsp.trans (same.core.trans ob.rsp.symm))
  obtain ⟨_, ca⟩ := capture_call a
  obtain ⟨_, cb⟩ := capture_call b
  have initTrace := initialize_public ca cb same
  rw [entryEvents, entryEvents, headTrace, captureTrace]
  exact congrArg (_ ++ ·) initTrace

set_option maxRecDepth 16000 in
theorem exit_public {base : Val} {a b : Invocation base} {s t : Cpu} (same : SamePublic a b)
    (left : RoundState a s 0) (right : RoundState b t 0)
    (pubS : Published a s (publishedAt s)) (pubT : Published b t (publishedAt t)) :
    wrapperEvents publish s = wrapperEvents publish t ∧
      wrapperEvents unwind (publishedAt s) = wrapperEvents unwind (publishedAt t) := by
  constructor
  · have nonNeg : negMask ∉ publish := no_neg_from_check (by decide +kernel)
    rw [events_ordinary _ _ nonNeg, events_ordinary _ _ nonNeg]
    exact copy_public .rsp .rbx 0 0 (fun i => if i = 0 then 4 else 5) (fun i => if i = 0 then 3 else 4)
      12 left.live right.live (by decide) (by decide) (left.pc.trans right.pc.symm)
      (left.active.trans (same.core.trans right.active.symm)) (left.output.trans (same.destination.trans right.output.symm))
  · have nonNeg : negMask ∉ unwind := no_neg_from_check (by decide +kernel)
    rw [events_ordinary _ _ nonNeg, events_ordinary _ _ nonNeg]
    exact caller_return_public 296#64 7 (pubS.pc.trans pubT.pc.symm)
      (pubS.stack.trans (same.core.trans pubT.stack.symm)) pubS.live pubT.live

end Discv5.Imported.Secp256k1PointMul.X86_64
