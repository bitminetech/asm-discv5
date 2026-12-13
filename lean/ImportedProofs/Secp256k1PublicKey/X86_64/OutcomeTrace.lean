import ImportedProofs.Secp256k1PublicKey.X86_64.Serial
import ImportedProofs.Secp256k1PublicKey.X86_64.ChildrenTrace
import ImportedProofs.Secp256k1PublicKey.X86_64.DispatchTrace
import ImportedProofs.Secp256k1PointAffine.X86_64.Bounds

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Secp256k1PointAffine.X86_64 (leaq)
open Secp256k1PointMul.X86_64 (instructionCount)
open Secp256k1PointAffine.X86_64.Bounds (maxSteps trace_bound)

private theorem mul_args_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents mulArguments s = publicEvents mulArguments t := by
  simp only [mulArguments, publicEvents, leaq]
  rw [step_lea _ _ _ ls rfl, step_lea _ _ _ lt rfl]
  rw [step_lea _ _ _ (by exact ls) rfl, step_lea _ _ _ (by exact lt) rfl]
  change [(s.rip, _, []), (s.rip + 8#64, _, []), (s.rip + 8#64 + 4#64, _, [])] =
    [(t.rip, _, []), (t.rip + 8#64, _, []), (t.rip + 8#64 + 4#64, _, [])]
  rw [pc]

private theorem trace_length (ops : List Instr) (s : Cpu) :
    (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [publicEvents, List.length_cons, ih]

theorem SuccessWitness.bound {base : Val} {a : Authority} {s : Cpu} {events : List Event}
    (h : SuccessWitness base a s events) :
    events.length ≤ instructionCount + maxSteps + 100 := by
  have cap := trace_bound h.childTrace.affineAdmission
  have three : mulArguments.length = 3 := by decide
  have two : affineArguments.length = 2 := by decide
  have eight : leave.length = 8 := by decide
  have first : dispatchCode.length = 34 := by decide +kernel
  rw [h.shape, h.childTrace.shape]
  simp only [List.length_append, List.length_singleton, trace_length, h.childTrace.productCount,
    first, preparations_checked.2.1, preparations_checked.2.2.2.2.2, three, two, eight]
  omega

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem SuccessWitness.public {base : Val} {a b : Authority} {s t : Cpu} {left right : List Event}
    (h : SuccessWitness base a s left) (j : SuccessWitness base b t right)
    (same : PublicEntry s t) (ls : s.ms = none) (lt : t.ms = none)
    (validS : validScalar (scalarOf s)) (validT : validScalar (scalarOf t))
    (mulTarget : canonical (mulBase base) = true) (affineTarget : canonical (affineBase base) = true) : left = right := by
  have dispatch := dispatch_public same ls lt
  unfold scalarOf at validS validT
  have ds : (dispatched s).rip = base + 0x71#64 := by rw [h.tested.rip, if_pos validS]
  have dt : (dispatched t).rip = base + 0x71#64 := by rw [j.tested.rip, if_pos validT]
  have stk : (dispatched s).regs.get .rsp = (dispatched t).regs.get .rsp := by
    rw [h.tested.stack, j.tested.stack, same.stack]
  have prep := prepare_public (ds.trans dt.symm) stk h.tested.live j.tested.live
  have preparePC : (preparedAt s).rip = (preparedAt t).rip := by
    rw [h.prepared.pc, j.prepared.pc, ds, dt]
  have prepareSP : (preparedAt s).regs.get .rsp = (preparedAt t).regs.get .rsp := by
    rw [h.prepared.stack, j.prepared.stack, stk]
  have args := mul_args_public preparePC h.prepared.live j.prepared.live
  have siteSP : (multiplyAt s).regs.get .rsp = (multiplyAt t).regs.get .rsp := by
    rw [h.arguments.stack, j.arguments.stack, prepareSP]
  have siteDst : (multiplyAt s).regs.get .rdi = (multiplyAt t).regs.get .rdi := by
    rw [h.arguments.dst, j.arguments.dst, prepareSP]
  have siteSrc : (multiplyAt s).regs.get .rdx = (multiplyAt t).regs.get .rdx := by rw [h.source, j.source, prepareSP]
  have siteD : (multiplyAt s).regs.get .rsi = (multiplyAt t).regs.get .rsi := by
    rw [h.arguments.input, j.arguments.input, prepareSP]
  have child := h.childTrace.public j.childTrace h.sitePC j.sitePC (h.arguments.live.trans h.prepared.live)
    (j.arguments.live.trans j.prepared.live) siteSP siteDst siteSrc siteD mulTarget affineTarget
  have exitPC := h.childResult.pc.trans j.childResult.pc.symm
  have exitSP := h.childResult.stack.trans (siteSP.trans j.childResult.stack.symm)
  have exitDst : h.tail.regs.get .rbp = j.tail.regs.get .rbp := by
    rw [h.childResult.output, j.childResult.output, h.arguments.output, j.arguments.output,
      h.prepared.output, j.prepared.output, h.tested.output, j.tested.output, same.output]
  have finish := publish_public exitPC exitSP exitDst h.childResult.live j.childResult.live
  have ps := publish_effect h.tail h.childResult.live
  have pt := publish_effect j.tail j.childResult.live
  have retPC := ps.pc.trans ((congrArg (· + 94#64) exitPC).trans pt.pc.symm)
  have retSP := ps.stack.trans (exitSP.trans pt.stack.symm)
  have exit := leave_public retPC retSP ps.live pt.live
  rw [h.shape, j.shape, dispatch, prep, args, child, finish, exit]

end Discv5.Imported.Secp256k1PublicKey.X86_64
