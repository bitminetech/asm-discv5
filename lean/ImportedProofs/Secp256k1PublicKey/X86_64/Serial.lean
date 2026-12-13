import ImportedProofs.Secp256k1PublicKey.X86_64.Prepare
import ImportedProofs.Secp256k1PublicKey.X86_64.SuccessReturn

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Secp256k1PointMul.X86_64 (Invocation CallableResult scalarAt pointAt source)
open Secp256k1PointAffine.X86_64 (WrapperEntry AuthorityWithin)

def scalarOf (s : Cpu) := decodePrivate (privateBytesAt (byteView s.mem) (s.regs.get .rdi))

def preparedAt (s : Cpu) := execute scalarAndGenerator (dispatched s)
def multiplyAt (s : Cpu) := execute mulArguments (preparedAt s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
structure SuccessStages (base : Val) (a : Authority) (s dispatchState preparedState multiplyState : Cpu) where
  copies : CopySeparation dispatchState
  prepare : DataGrants a scalarAndGenerator dispatchState
  arguments : DataGrants a mulArguments preparedState
  mulCallSite : CallSite base a multiplyState
  mulTarget : canonical (mulBase base) = true
  affineTarget : canonical (affineBase base) = true
  product : Invocation (mulBase base)
  mulCPU : product.cpu = step mulBranch multiplyState
  authority : AuthorityWithin product.authority a
  scalar : scalarAt product.cpu = scalarOf s
  generatorValue : pointAt product.cpu.mem (source product.cpu).base = generator
  affine : ∀ out, CallableResult product out →
    DataGrants a affineArguments out ∧ CallSite base a (affineSite out) ∧ WrapperEntry (enterAffine out) a
  finish : ∀ out events, LinkedReplay (familyAt base) a multiplyState events out → ChildResult base multiplyState out (scalarOf s) → SuccessReturnAdmission base a s out

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
structure SuccessWitness (base : Val) (a : Authority) (s : Cpu) (events : List Event) where
  tested : Dispatched base s (dispatched s)
  prepared : Prepared (dispatched s) (preparedAt s)
  arguments : Arguments (preparedAt s) (multiplyAt s) 17 128 0
  source : (multiplyAt s).regs.get .rdx = (preparedAt s).regs.get .rsp + 32#64
  sitePC : (multiplyAt s).rip = base + BitVec.ofNat 64 mulCall
  childEvents : List Event
  childTrace : ChildTrace base a (multiplyAt s) childEvents
  tail : Cpu
  childResult : ChildResult base (multiplyAt s) tail (scalarOf s)
  shape : events = ((((publicEvents dispatchCode s ++ publicEvents scalarAndGenerator (dispatched s)) ++
    publicEvents mulArguments (preparedAt s)) ++ childEvents) ++
    (publicEvents publish tail ++ publicEvents leave (execute publish tail)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem successful_serial_traced {base : Val} {a : Authority} {s : Cpu}
    (admitted : DispatchAdmission base s a) (valid : validScalar (scalarOf s))
    (stages : SuccessStages base a s (dispatched s) (preparedAt s) (multiplyAt s)) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ ReturnedSuccess s t (scalarOf s) ∧
      Nonempty (SuccessWitness base a s events) := by
  obtain ⟨validation, _, tested⟩ := dispatch_replay_traced admitted
  have pc : (dispatched s).rip = base + 0x71#64 := by
    unfold scalarOf at valid
    rw [tested.rip, if_pos valid]
  have prepared := prepare_effect (dispatched s) tested.live stages.copies
  have before : (preparedAt s).rip = base + 0xfd#64 := by
    rw [show (preparedAt s).rip = _ from prepared.pc, pc]
    simp [BitVec.add_assoc]
  obtain ⟨copy, _⟩ := wrapper_fragment_traced preparations_checked.1 pc
    (validation.keeps_code admitted.code admitted.loaded) admitted.code stages.prepare prepared.live
  obtain ⟨args, source⟩ := mul_arguments (preparedAt s) prepared.live
  have site : (multiplyAt s).rip = base + BitVec.ofNat 64 mulCall := by
    rw [show (multiplyAt s).rip = _ from args.pc, before]
    simp [mulCall, BitVec.add_assoc]
  have live : (multiplyAt s).ms = none := args.live.trans prepared.live
  have dst : (multiplyAt s).regs.get .rdi = (multiplyAt s).regs.get .rsp + 128#64 := by
    rw [show (multiplyAt s).regs.get .rsp = _ from args.stack]
    exact args.dst
  obtain ⟨arguments, _⟩ := wrapper_fragment_traced preparations_checked.2.2.1 before
    (copy.keeps_code admitted.code (validation.keeps_code admitted.code admitted.loaded))
    admitted.code stages.arguments live
  obtain ⟨childEvents, result, children, effect, ⟨childTrace⟩⟩ :=
    child_calls_traced site live stages.mulCallSite dst stages.mulTarget stages.affineTarget stages.product
      stages.mulCPU stages.authority stages.scalar valid stages.generatorValue stages.affine
  have stack : (multiplyAt s).regs.get .rsp = s.regs.get .rsp - 344#64 :=
    args.stack.trans (prepared.stack.trans tested.stack)
  have out : (multiplyAt s).regs.get .rbp = s.regs.get .rsi :=
    args.output.trans (prepared.output.trans tested.output)
  obtain ⟨lastEvents, t, finished, _, returned, shape⟩ :=
    success_return_traced effect stack out (stages.finish result childEvents children effect)
  exact ⟨_, t, ((((validation.append copy).append arguments).append children).append finished), returned,
    ⟨⟨tested, prepared, args, source, site, childEvents, childTrace, result, effect,
      by rw [shape]⟩⟩⟩

theorem successful_serial {base : Val} {a : Authority} {s : Cpu}
    (admitted : DispatchAdmission base s a) (valid : validScalar (scalarOf s))
    (stages : SuccessStages base a s (dispatched s) (preparedAt s) (multiplyAt s)) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ ReturnedSuccess s t (scalarOf s) := by
  obtain ⟨events, t, run, result, _⟩ := successful_serial_traced admitted valid stages
  exact ⟨events, t, run, result⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
