import ImportedProofs.Secp256k1LiftX.X86_64.FieldFrame
import ImportedProofs.Secp256k1LiftX.X86_64.ImageValues

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs tableRegion)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode fieldRead fieldRun leafTrace mul_field_effect
  add_field_effect sub_field_effect mul_inputs)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def CallSite.fieldOp : CallSite → FieldOp
  | .radicand => .add
  | .negate => .sub
  | _ => .mul

def CallSite.afterField (site : CallSite) (s : Cpu) : Cpu :=
  fieldRun site.fieldOp (site.enter s)

theorem CallSite.field_target (site : CallSite) (field : site ≠ .candidate) :
    site.targetOffset = (fieldRoutine site.fieldOp).offset := by
  cases site <;> first | rfl | exact (field rfl).elim

def fieldFrame (s : Cpu) : Region := Crypto.HMACSHA256.regionSlice (stackReserve s) 128 56

structure LeafReady (base : Val) (a : Authority) (op : FieldOp) (s : Cpu) : Prop where
  entry : s.rip = (fieldRoutine op).address base
  loaded : loaded (fieldRoutine op).bytes ((fieldRoutine op).address base) s
  code : CodeAuthority (fieldRoutine op).bytes ((fieldRoutine op).address base) a
  data : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode op) s
  live : (fieldRun op s).ms = none
  mul : op = .mul → Crypto.P256.ModMul.X86_64.InputValues s

def CallSite.fieldTrace (site : CallSite) (s : Cpu) :=
  site.enterTrace s ++ leafTrace site.fieldOp (site.enter s)

structure FieldOutcome (site : CallSite) (s t : Cpu) (a : Authority) : Prop where
  next : (site.afterField t).rip = s.rip + BitVec.ofNat 64 (site.callOffset + 5)
  context : BodyContext s (site.afterField t)
  parity : (site.afterField t).regs.get .r12 = t.regs.get .r12
  value : (readLimbs (site.afterField t).mem (site.resultRegion s).base).value =
    fieldValue site.fieldOp prime (readLimbs t.mem (site.leftRegion s).base).value
      (readLimbs t.mem (site.rightRegion s).base).value
  path : ∃ events, LinkedReplay (family s.rip) (restrictAuthority (scope s) a) t events (site.afterField t)
  exactPath : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) t (site.fieldTrace t) (site.afterField t)
  ready : LeafReady s.rip (restrictAuthority (scope s) a) site.fieldOp (site.enter t)
  stable : ∀ p, ¬(fieldFrame s).Contains p → ¬(site.resultRegion s).Contains p →
    (site.afterField t).mem.read p = t.mem.read p

private theorem field_read (s : Cpu) (r : GPR) :
    fieldRead s r = readLimbs s.mem (s.regs.get r) := by
  simp only [fieldRead, Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, byteView_read64]

attribute [local irreducible] CallSite.enter fieldRead fieldRun readLimbs

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem Invocation.field_step {s t : Cpu} {a : Authority} {trace} (h : Invocation s a)
    (site : CallSite) (field : site ≠ .candidate) (ctx : BodyContext s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset)
    (past : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    (left : (readLimbs t.mem (site.leftRegion s).base).value < prime)
    (right : (readLimbs t.mem (site.rightRegion s).base).value < prime) :
    FieldOutcome site s t a := by
  let u := site.enter t
  let op := site.fieldOp
  let restricted := h.restrict
  obtain ⟨called, transfer⟩ := restricted.linked_call_exact site ctx pc past
  have history := past.append transfer
  have ⟨frameAddr, _, linkAddr, _, resultAddr, _, _⟩ := called.field_regions ctx pc
  have ⟨l, r⟩ := restricted.operand_mem ctx pc called
  have w := restricted.field_windows ctx pc called
  have shape := restricted.mul_footprints ctx pc called
  have config : u.regs.get .rcx = s.rip + 0x1358#64 := called.modulus.trans ctx.table
  have modValue : (fieldRead u .rcx).value = prime := by
    rw [field_read, config, h.image_limbs history (off := 0x1358) (by decide)]
    exact h.modulus
  have invValue : (u.mem.readSize .q (u.regs.get .rcx + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [config, BitVec.add_assoc]
    change (u.mem.readSize .q (s.rip + 0x1378#64)).toNat = _
    rw [h.image_qword history (off := 0x1378) (by decide)]
    have original := h.inverse
    change (s.mem.readSize .q (s.rip + 0x1358#64 + 32#64)).toNat = _ at original
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using original
  have left_eq : (fieldRead u .rsi).value = (readLimbs t.mem (site.leftRegion s).base).value := by
    rw [field_read, l]
  have right_eq : (fieldRead u .rdx).value = (readLimbs t.mem (site.rightRegion s).base).value := by
    rw [field_read, r]
  have lhs : (fieldRead u .rsi).value < (fieldRead u .rcx).value := by rwa [left_eq, modValue]
  have rhs : (fieldRead u .rdx).value < (fieldRead u .rcx).value := by rwa [right_eq, modValue]
  have modOk : Crypto.P256.ModMul.Modulus (fieldRead u .rcx).value
      (u.mem.readSize .q (u.regs.get .rcx + 32#64)).toNat := by
    rw [modValue, invValue]
    exact modulus_inverse
  obtain ⟨words, effect⟩ : ∃ words, FieldEffect op u (fieldRun op u) words := by
    cases op
    · exact mul_field_effect u shape called.live (called.link_canonical restricted) modOk rhs
    · exact add_field_effect u (restricted.leaf_operands ctx pc called lhs rhs)
    · exact sub_field_effect u (restricted.leaf_operands ctx pc called lhs rhs)
  have entry : u.rip = (family s.rip).address (fieldRoutine op) := by
    rw [called.pc, site.field_target field]
    rfl
  have mulArgs := mul_inputs u shape called.live modOk rhs
  have data := w.grants op (fun _ => mulArgs) effect.live
  have image := history.keeps_code (restricted.executable (fieldRoutine op)) (h.code (fieldRoutine op))
  have executable := restricted.executable (fieldRoutine op)
  have child := field_replay op entry image ⟨executable.code, executable.separate⟩ data effect.live
  have resumed := FieldEffect.body ctx called effect
  have target : canonical (s.rip + BitVec.ofNat 64 site.targetOffset) = true :=
    h.near site.targetOffset (by change site.targetOffset < 0x14e8; cases site <;> decide)
  have parity : (fieldRun op u).regs.get .r12 = u.regs.get .r12 := by
    cases op
    · obtain ⟨_, result⟩ := Crypto.P256.ModMul.X86_64.native_result_with_frame u mulArgs
        shape.stack shape.result shape.stackResult (called.link_canonical restricted)
      simpa only [fieldRun, Crypto.X86_64.savedReg] using result.saved 2
    · have operands := restricted.leaf_operands ctx pc called lhs rhs
      obtain ⟨_, _, _, _, regs⟩ := Crypto.P256.ModAdd.X86_64.serial_effect u operands.live
        operands.modulusSeparate operands.returnSeparate operands.returns
      simpa only [fieldRun] using regs .r12 (by decide +kernel)
    · have operands := restricted.leaf_operands ctx pc called lhs rhs
      obtain ⟨_, _, _, _, regs⟩ := Crypto.P256.ModSub.X86_64.serial_effect u operands.live
        operands.modulusSeparate operands.returnSeparate operands.returns
      simpa only [fieldRun] using regs .r12 (by decide +kernel)
  refine ⟨resumed.1, resumed.2, parity.trans (site.enter_keeps_tag pc ctx.live target),
    ?_, ⟨_, transfer.append child⟩, transfer.append child,
    ⟨entry, image, executable, data, effect.live, fun _ => mulArgs⟩, ?_⟩
  · have outPtr : u.regs.get .rdi = (site.resultRegion s).base := congrArg Region.base resultAddr
    have result := field_readback effect
    rw [outPtr] at result
    change (readLimbs (fieldRun op u).mem (site.resultRegion s).base).value = _
    rw [result, effect.value, modValue, left_eq, right_eq]
  · intro p awayFrame awayResult
    have outsideFrame : ¬(Crypto.P256.ModMul.X86_64.stackRegion u).Contains p := by rwa [frameAddr]
    have beyondFrame := Crypto.ARM64.Imported.caller_outside_delta _ shape.stack p outsideFrame
    change 56 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase u).toNat at beyondFrame
    have beyondResult := Crypto.ARM64.Imported.caller_outside_delta _ shape.result p
      (show ¬(Crypto.P256.ModMul.X86_64.resultRegion u).Contains p by rwa [resultAddr])
    change 32 ≤ (p - u.regs.get .rdi).toNat at beyondResult
    have outsideLink : ¬(Crypto.P256.ModMul.X86_64.linkRegion u).Contains p := by
      intro hit
      have inside := Crypto.HMACSHA256.regionSlice_subset (stackReserve s) 176 8 128 56
        restricted.stackRead.extent (by decide) (by decide) (by change 184 ≤ 432; decide)
      rw [linkAddr] at hit
      apply outsideFrame
      rw [frameAddr]
      exact inside p hit
    have beyondLink := Crypto.ARM64.Imported.caller_outside_delta _ w.link.extent p outsideLink
    change 8 ≤ (p - u.regs.get .rsp).toNat at beyondLink
    rw [called.stack] at beyondLink
    exact (field_keeps_byte effect p beyondResult (fun _ => by omega)).trans (called.keeps_byte p beyondLink)

theorem FieldOutcome.keeps_limbs {site : CallSite} {s t : Cpu} {a : Authority}
    (h : FieldOutcome site s t a) (r : Region) (valid : r.Valid) (room : 32 ≤ r.bytes)
    (frame : (fieldFrame s).Disjoint r) (result : (site.resultRegion s).Disjoint r) :
    readLimbs (site.afterField t).mem r.base = readLimbs t.mem r.base := by
  apply limbs_unchanged
  intro i bound
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset r valid i (by omega)
  exact h.stable _ (fun touched => frame _ ⟨touched, hit⟩) (fun touched => result _ ⟨touched, hit⟩)

end Discv5.Imported.Secp256k1LiftX.X86_64
