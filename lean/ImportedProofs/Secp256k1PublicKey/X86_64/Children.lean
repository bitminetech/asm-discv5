import ImportedProofs.Secp256k1PublicKey.X86_64.Arguments
import ImportedProofs.Secp256k1PublicKey.X86_64.SuccessMath
import ImportedProofs.Secp256k1PointAffine.X86_64.Equal

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (counter_frame)
open Crypto.X86_64 (DataByte Event savedReg platformState)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointMul.X86_64 (Invocation CallableResult CallableTrace CallEffect call_effect
  scalarAt pointAt source destination)
open Secp256k1PointAffine.X86_64 (WrapperEntry outputPair xValue yValue zValue nativeTrace
  ExitResult restrictAuthority restricted_scoped scope replay_widen restrict_authority_within AuthorityWithin)

def affineSite (s : Cpu) : Cpu := execute affineArguments s
def enterAffine (s : Cpu) : Cpu := step affineBranch (affineSite s)

private theorem affine_serial {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    ∃ out, LinkedReplay (Secp256k1PointAffine.X86_64.familyAt s.rip) a s (nativeTrace h) out ∧
      ExitResult s out ∧
      outputPair s out.mem = Secp256k1PointAffine.affine (xValue s) (yValue s) (zValue s) ∧
      (∀ p, ¬ (Secp256k1PointAffine.X86_64.callStack s).Contains p →
        ¬ (Secp256k1PointAffine.X86_64.callOutput s).Contains p → out.mem.read p = s.mem.read p) := by
  let view := h.restrict
  let rights := restricted_scoped (scope s) a
  let stages := view.products rights
  have abi := stages.exit
  refine ⟨_, replay_widen stages.exit_replay (restrict_authority_within (scope s) a),
    abi.1, by rw [abi.2]; exact stages.coordinates, ?_⟩
  intro p stack output
  exact stages.exit_replay.keeps_unwritable p (fun hit => hit.2.elim stack output)

theorem mul_branch_effect {base : Val} {s : Cpu} (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 mulCall) (target : canonical (mulBase base) = true) :
    CallEffect (mulBase base) (base + 0x113#64) s (step mulBranch s) := by
  exact call_effect live (by rw [pc]; simp [mulCall, BitVec.add_assoc])
    (by simp [mulBase, mulOffset, BitVec.add_assoc]) target

theorem affine_branch_effect {base : Val} {s : Cpu} (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 affineCall) (target : canonical (affineBase base) = true) :
    CallEffect (affineBase base) (base + 0x128#64) s (step affineBranch s) := by
  exact call_effect live (by rw [pc]; simp [affineCall, BitVec.add_assoc])
    (by simp [affineBase, affineOffset, BitVec.add_assoc]) target

structure CallSite (base : Val) (a : Authority) (s : Cpu) : Prop where
  image : loaded instructions base s
  code : CodeAuthority instructions base a
  slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p

def childScratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 920#64, 920⟩
def childOutputs (s : Cpu) : Region := ⟨s.regs.get .rsp + 128#64, 160⟩

set_option maxRecDepth 8000 in
private theorem child_slices (s : Cpu) :
    let slice := Crypto.HMACSHA256.regionSlice
    slice (childScratch s) 0 912 = ⟨s.regs.get .rsp - 8#64 - 912#64, 912⟩ ∧
    slice (childScratch s) 608 304 = ⟨s.regs.get .rsp - 8#64 - 304#64, 304⟩ ∧
    slice (childScratch s) 912 8 = ⟨s.regs.get .rsp - 8#64, 8⟩ ∧
    slice (childOutputs s) 0 96 = ⟨s.regs.get .rsp + 128#64, 96⟩ ∧
    slice (childOutputs s) 96 64 = ⟨s.regs.get .rsp + 224#64, 64⟩ := by
  simp only [Crypto.HMACSHA256.regionSlice, childScratch, childOutputs, BitVec.add_zero]
  repeat' apply And.intro
  all_goals first | rfl | (congr 1; bv_omega)

structure ChildResult (base : Val) (s t : Cpu) (d : Nat) : Prop where
  pc : t.rip = base + 0x128#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  point : Matches d (.valid (encodeCoordinates (readLimbs t.mem (t.regs.get .rsp + 224#64)).value
    (readLimbs t.mem (t.regs.get .rsp + 256#64)).value))
  frame : (childScratch s).Valid → (childOutputs s).Valid →
    ∀ p, ¬ (childScratch s).Contains p → ¬ (childOutputs s).Contains p →
      t.mem.read p = s.mem.read p

def callEvent (op : Instr) (s : Cpu) : Event :=
  (s.rip, op, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
structure ChildTrace (base : Val) (a : Authority) (s : Cpu) (events : List Event) where
  invocation : Invocation (mulBase base)
  invocationCPU : invocation.cpu = step mulBranch s
  mulEvents : List Event
  product : CallableTrace invocation mulEvents
  productCount : mulEvents.length = Secp256k1PointMul.X86_64.instructionCount
  productState : Cpu
  productPC : productState.rip = base + 0x113#64
  productStack : productState.regs.get .rsp = s.regs.get .rsp
  productLive : productState.ms = none
  affineAdmission : WrapperEntry (enterAffine productState) a
  shape : events = ((([callEvent mulBranch s] ++ mulEvents) ++ publicEvents affineArguments productState) ++
    [callEvent affineBranch (affineSite productState)]) ++ nativeTrace affineAdmission

private theorem replay_widen_wrapper {base : Val} {child parent : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (familyAt base) child s events t) (rights : AuthorityWithin child parent) :
    LinkedReplay (familyAt base) parent s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live fetched form seen (rights.grants grants) ih

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem child_calls_traced {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 mulCall) (live : s.ms = none)
    (atMul : CallSite base a s) (dst : s.regs.get .rdi = s.regs.get .rsp + 128#64)
    (mulTarget : canonical (mulBase base) = true) (affineTarget : canonical (affineBase base) = true)
    (inv : Invocation (mulBase base)) (mulCPU : inv.cpu = step mulBranch s) (authority : AuthorityWithin inv.authority a)
    (scalar : scalarAt inv.cpu = d) (valid : validScalar d)
    (gen : pointAt inv.cpu.mem (source inv.cpu).base = generator)
    (next : ∀ out, CallableResult inv out →
      DataGrants a affineArguments out ∧ CallSite base a (affineSite out) ∧ WrapperEntry (enterAffine out) a) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ ChildResult base s t d ∧
      Nonempty (ChildTrace base a s events) := by
  have call := mul_branch_effect live pc mulTarget
  have callRun := call_replay pc atMul.image atMul.code live (by decide) (by decide) call_decoding.1 atMul.slot
  obtain ⟨mulEvents, mulOut, mulRun, productCount, computed, productTrace⟩ := Secp256k1PointMul.X86_64.callable inv
  have widened := replay_widen_wrapper (embed_mul (base := base) mulRun) authority
  rw [mulCPU] at widened
  have mulPC : mulOut.rip = base + 0x113#64 := by
    rw [computed.returned.pc, mulCPU, call.returned]
  have mulSP : mulOut.regs.get .rsp = s.regs.get .rsp := by
    rw [computed.returned.stack, mulCPU, call.rsp, BitVec.sub_add_cancel]
  have mulOutput : mulOut.regs.get .rbp = s.regs.get .rbp := by
    rw [show mulOut.regs.get .rbp = inv.cpu.regs.get .rbp from computed.returned.saved ⟨1, by decide⟩,
      mulCPU, call.retained .rbp (by decide)]
  obtain ⟨grants, atAffine, admission⟩ := next mulOut computed
  let site := affineSite mulOut
  let q := enterAffine mulOut
  have args := affine_arguments mulOut computed.returned.live
  have sitePC : site.rip = base + BitVec.ofNat 64 affineCall := by
    rw [show site.rip = _ from args.pc, mulPC]
    simp [affineCall, BitVec.add_assoc]
  have siteLive : site.ms = none := args.live.trans computed.returned.live
  have mulImages := widened.keeps_code atMul.code (callRun.keeps_code atMul.code atMul.image)
  obtain ⟨argsRun, _⟩ := wrapper_fragment_traced preparations_checked.2.2.2.1 mulPC
    mulImages atMul.code grants siteLive
  have affine := affine_branch_effect siteLive sitePC affineTarget
  have affineRun := call_replay sitePC atAffine.image atAffine.code siteLive
    (by decide) (by decide) call_decoding.2 atAffine.slot
  obtain ⟨t, childRun, returned, values, affineKeeps⟩ := affine_serial admission
  have qPC : q.rip = affineBase base := affine.pc
  rw [qPC] at childRun
  have qInput : q.regs.get .rsi = (destination inv.cpu).base := by
    rw [show q.regs.get .rsi = _ from affine.retained .rsi (by decide), show site.regs.get .rsi = _ from args.input,
      mulSP, mulCPU]
    change _ = (step mulBranch s).regs.get .rdi
    rw [call.retained .rdi (by decide), dst]
  have qOutput : q.regs.get .rdi = s.regs.get .rsp + 224#64 := by
    rw [show q.regs.get .rdi = _ from affine.retained .rdi (by decide), show site.regs.get .rdi = _ from args.dst, mulSP]
  have qSaved : q.regs.get .rbp = s.regs.get .rbp :=
    (affine.retained .rbp (by decide)).trans (args.output.trans mulOutput)
  have sp : t.regs.get .rsp = s.regs.get .rsp := by
    rw [returned.stack, show q.regs.get .rsp = _ from affine.rsp, BitVec.sub_add_cancel,
      show site.regs.get .rsp = _ from args.stack, mulSP]
  have out : outputPair q t.mem =
      ((readLimbs t.mem (t.regs.get .rsp + 224#64)).value,
       (readLimbs t.mem (t.regs.get .rsp + 256#64)).value) := by
    unfold outputPair Secp256k1PointAffine.X86_64.callOutput
    rw [sp, qOutput]
    simp [BitVec.add_assoc]
  refine ⟨_, t, ((((callRun.append widened).append argsRun).append affineRun).append
    (embed_affine childRun)), ?_,
    ⟨⟨inv, mulCPU, mulEvents, productTrace, productCount, mulOut, mulPC, mulSP, computed.returned.live, admission, rfl⟩⟩⟩
  refine ⟨returned.pc.trans affine.returned, sp,
    (returned.saved ⟨1, by decide⟩).trans qSaved, returned.live, ?_, ?_⟩
  rotate_left
  · intro scratch outputs p outsideStack outsideOutput
    obtain ⟨mulStack, affStack, linkSlot, mulOutputArea, affOutputArea⟩ := child_slices s
    have linkValid := Crypto.HMACSHA256.regionSlice_valid _ 912 8 scratch (by change 920 ≤ 920; decide)
    have linkAway : ¬ (Crypto.HMACSHA256.regionSlice (childScratch s) 912 8).Contains p :=
      fun hit => outsideStack (Crypto.HMACSHA256.regionSlice_inside _ 912 8 scratch (by change 920 ≤ 920; decide) _ hit)
    have linkOffset : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat := by
      have delta := caller_outside_delta _ linkValid p linkAway
      rw [linkSlot] at delta
      exact delta
    have spSite : site.regs.get .rsp = s.regs.get .rsp := args.stack.trans mulSP
    have beforeAffineSP : q.regs.get .rsp = s.regs.get .rsp - 8#64 := affine.rsp.trans
      (congrArg (· - 8#64) spSite)
    have aStack : ¬ (Secp256k1PointAffine.X86_64.callStack q).Contains p := by
      unfold Secp256k1PointAffine.X86_64.callStack Crypto.HMACSHA256.stackRegion
      rw [beforeAffineSP, ← affStack]
      exact fun hit => outsideStack (Crypto.HMACSHA256.regionSlice_inside _ 608 304 scratch
        (by change 912 ≤ 920; decide) _ hit)
    have aOut : ¬ (Secp256k1PointAffine.X86_64.callOutput q).Contains p := by
      unfold Secp256k1PointAffine.X86_64.callOutput
      rw [qOutput, ← affOutputArea]
      exact fun hit => outsideOutput (Crypto.HMACSHA256.regionSlice_inside _ 96 64 outputs
        (by change 160 ≤ 160; decide) _ hit)
    have mStack : ¬ (Secp256k1PointMul.X86_64.stack inv.cpu).Contains p := by
      unfold Secp256k1PointMul.X86_64.stack Secp256k1PointMul.X86_64.privateBytes
      rw [mulCPU, call.rsp]
      rw [← mulStack]
      exact fun hit => outsideStack (Crypto.HMACSHA256.regionSlice_inside _ 0 912 scratch
        (by change 912 ≤ 920; decide) _ hit)
    have mOut : ¬ (destination inv.cpu).Contains p := by
      unfold destination
      rw [mulCPU, call.retained .rdi (by decide), dst, ← mulOutputArea]
      exact fun hit => outsideOutput (Crypto.HMACSHA256.regionSlice_inside _ 0 96 outputs
        (by change 96 ≤ 160; decide) _ hit)
    refine (affineKeeps p aStack aOut).trans ?_
    rw [show q.mem = _ from affine.memory, show site.mem = _ from args.memory, spSite]
    refine (counter_frame _ _ _ _ linkOffset).trans ((computed.frame p mStack mOut).trans ?_)
    rw [mulCPU, call.memory]
    exact counter_frame _ _ _ _ linkOffset
  have qMemory : q.mem = site.mem.writeSize .q (site.regs.get .rsp - 8#64) (base + 0x128#64) :=
    affine.memory
  have sourceSame : ∀ off : Val, off = 0 ∨ off = 32 ∨ off = 64 →
      (readLimbs q.mem ((destination inv.cpu).base + off)).value =
        (readLimbs mulOut.mem ((destination inv.cpu).base + off)).value := by
    intro off fit
    rw [qMemory, show site.mem = _ from args.memory, show site.regs.get .rsp = _ from args.stack, mulSP]
    have pointer : (destination inv.cpu).base = s.regs.get .rsp + 128#64 := by
      rw [mulCPU]
      exact (call.retained .rdi (by decide)).trans dst
    rw [pointer]
    have word (offset : Val) (lo : 128 ≤ offset.toNat) (hi : offset.toNat ≤ 216) :
        (mulOut.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x128#64)).readSize .q
          (s.regs.get .rsp + offset) = mulOut.mem.readSize .q (s.regs.get .rsp + offset) := by
      rw [BitVec.sub_eq_add_neg]
      apply Crypto.X86_64.stack_read_other
      intro i
      have fit := i.isLt
      bv_omega
    rcases fit with rfl | rfl | rfl <;>
      simp only [Crypto.P256.ModMul.X86_64.readLimbs, BitVec.add_assoc, BitVec.reduceAdd]
    · rw [word 128#64 (by decide) (by decide), word 136#64 (by decide) (by decide),
        word 144#64 (by decide) (by decide), word 152#64 (by decide) (by decide)]
    · rw [word 160#64 (by decide) (by decide), word 168#64 (by decide) (by decide),
        word 176#64 (by decide) (by decide), word 184#64 (by decide) (by decide)]
    · rw [word 192#64 (by decide) (by decide), word 200#64 (by decide) (by decide),
        word 208#64 (by decide) (by decide), word 216#64 (by decide) (by decide)]
  have result := child_arithmetic scalar valid gen computed qInput
    (fun off fit => by simpa only [valueAt_limbs] using sourceSame off fit) values
  rw [out] at result
  exact result

theorem child_calls {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 mulCall) (live : s.ms = none)
    (atMul : CallSite base a s) (dst : s.regs.get .rdi = s.regs.get .rsp + 128#64)
    (mulTarget : canonical (mulBase base) = true) (affineTarget : canonical (affineBase base) = true)
    (inv : Invocation (mulBase base)) (mulCPU : inv.cpu = step mulBranch s) (authority : AuthorityWithin inv.authority a)
    (scalar : scalarAt inv.cpu = d) (valid : validScalar d)
    (gen : pointAt inv.cpu.mem (source inv.cpu).base = generator)
    (next : ∀ out, CallableResult inv out →
      DataGrants a affineArguments out ∧ CallSite base a (affineSite out) ∧ WrapperEntry (enterAffine out) a) :
    ∃ events t, LinkedReplay (familyAt base) a s events t ∧ ChildResult base s t d := by
  obtain ⟨events, t, run, returned, _⟩ :=
    child_calls_traced pc live atMul dst mulTarget affineTarget inv mulCPU authority scalar valid gen next
  exact ⟨events, t, run, returned⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
