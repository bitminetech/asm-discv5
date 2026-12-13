import ImportedProofs.Secp256k1PointMul.ARM64.Round
import ImportedProofs.Secp256k1PointMul.ARM64.SelectPublic

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1PointAdd.ARM64 (PublicFrame)

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  output : (destination a.cpu).base = (destination b.cpu).base
  scalar : (scalar a.cpu).base = (scalar b.cpu).base
  source : (source a.cpu).base = (source b.cpu).base
  continuation : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

theorem SamePublic.core {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {s t : Arm64.State} (left : Active a s) (right : Active b t) : s.sp = t.sp :=
  left.stackAt.trans ((congrArg (fun p : Word => p - 384#64) same.stack).trans right.stackAt.symm)

theorem paired_fragment {base : Word} {off : Nat} {ops : List Arm64.Instr}
    {known final : List (BitVec 5)} {s t : Arm64.State}
    (form : checkStraightLine program off ops = true)
    (cert : PublicFrame known ops final)
    (same : PublicRegisters known s t)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loadedS : ImagesLoaded base s.mem) (loadedT : ImagesLoaded base t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running)
    (endPc : (runDecoded ops s).pc = (runDecoded ops t).pc) :
    decodedEvents ops s = decodedEvents ops t ∧ PublicRegisters final (runDecoded ops s) (runDecoded ops t) := by
  obtain ⟨left, runS⟩ := fragment_replay form pc (loadedS .wrapper) liveS
  obtain ⟨right, runT⟩ := fragment_replay form (same.pc.symm.trans pc) (loadedT .wrapper) liveT
  rw [← runS.decoded_events, ← runT.decoded_events]
  exact cert.paired runS runT same endPc

theorem doubleArgs_public : PublicFrame [] doubleArguments [] :=
  .normal (next := []) rfl rfl (.normal (next := []) rfl rfl (.nil []))

theorem addArgs_public : PublicFrame [] addArguments [] :=
  .normal (next := []) rfl rfl (.normal (next := []) rfl rfl (.normal (next := []) rfl rfl (.nil [])))

private theorem branch_link_public {s t : Arm64.State} (displacement : Word)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl displacement) s = instructionObservation (.bl displacement) t := by
  change (⟨s.pc, s.pc + displacement, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + displacement, t.sp, t.sp, []⟩
  rw [pc, sp]

set_option linter.unusedSimpArgs false in
private theorem mask_trace (s : Arm64.State) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddress s i) 8 = true) :
    maskEvents s =
    let pc := s.pc
    let sp := s.sp
    [⟨pc, pc + 4#64, sp, sp, []⟩,
      ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, scalarAddress s i, 8⟩]⟩,
      ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
      ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
      ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
      ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
      ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩] := by
  let q := execute limbIndex s
  have mode : Arm64.evalAddrMode q scalarOperand = (scalarAddress s i, none) :=
    Prod.ext (limb_setup s i index) rfl
  have rd : q.mem.canRead (scalarAddress s i) 8 = true := read
  have aligned : Arm64.checkAddrSPAligned q scalarOperand = true := rfl
  have load : execute (.ldr .W64 .X64 false .x10 scalarOperand) q =
      (q.writeReg64 .x10 (q.mem.read64 (scalarAddress s i))).advancePC := by
    simp [execute, Arm64.execInstWithSvc, Arm64.execLdr, aligned, mode, rd,
      Arm64.Memory.readSized, Arm64.MemWidth.bytes, Arm64.State.writeReg]
  let p := runDecoded scalarPrefix s
  let z := execute scalarShift p
  have loadState : p = (q.writeReg64 .x10 (q.mem.read64 (scalarAddress s i))).advancePC := load
  have ppc : p.pc = s.pc + 8 := (scalar_prefix_effect s i index read).2.2.2.2.2
  have psp : p.sp = s.sp := by rw [loadState]; rfl
  have sComputed : q.pc = s.pc + 4 ∧ q.sp = s.sp := ⟨rfl, rfl⟩
  have first : decodedEvents scalarPrefix s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
        ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, [⟨false, scalarAddress s i, 8⟩]⟩] := by
    change [instructionObservation limbIndex s,
      instructionObservation (.ldr .W64 .X64 false .x10 scalarOperand) q] = _
    change ([⟨s.pc, q.pc, s.sp, q.sp, []⟩,
      ⟨q.pc, (execute (.ldr .W64 .X64 false .x10 scalarOperand) q).pc,
        q.sp, (execute (.ldr .W64 .X64 false .x10 scalarOperand) q).sp,
        dataAccesses (.ldr .W64 .X64 false .x10 scalarOperand) q⟩] : List InstructionObservation) = _
    rw [show execute (.ldr .W64 .X64 false .x10 scalarOperand) q = p from load.trans loadState.symm,
      sComputed.1, sComputed.2, ppc, psp]
    simp only [dataAccesses, mode]
    rfl
  have shiftObs : instructionObservation scalarShift p =
      ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩ := by
    change (⟨p.pc, (execute scalarShift p).pc, p.sp, (execute scalarShift p).sp, []⟩ : InstructionObservation) = _
    rw [shift_effect]
    change (⟨p.pc, p.pc + 4, p.sp, p.sp, []⟩ : InstructionObservation) = _
    rw [ppc, psp, BitVec.add_assoc]
    rfl
  have zpc : z.pc = s.pc + 12 := by
    unfold z
    rw [shift_effect, pc_advance]
    change p.pc + 4 = _
    rw [ppc, BitVec.add_assoc]
    rfl
  have zsp : z.sp = s.sp := psp
  have tailObs (v : Arm64.State) :
      decodedEvents scalarTail v =
      [⟨v.pc, v.pc + 4#64, v.sp, v.sp, []⟩,
       ⟨v.pc + 4#64, v.pc + 8#64, v.sp, v.sp, []⟩,
       ⟨v.pc + 8#64, v.pc + 12#64, v.sp, v.sp, []⟩,
       ⟨v.pc + 12#64, v.pc + 16#64, v.sp, v.sp, []⟩] := by
    simp (config := {decide := true}) [scalarTail, decodedEvents, instructionObservation, dataAccesses,
      Crypto.P256.ModPow.ARM64.address, execute, Arm64.execInstWithSvc, Arm64.execLogicalImm,
      Arm64.execAddSubShift, Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalLogical,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      BitVec.add_assoc]
  change decodedEvents scalarPrefix s ++ [instructionObservation scalarShift p] ++ decodedEvents scalarTail z = _
  rw [first, shiftObs, tailObs, zpc, zsp]
  simp only [BitVec.add_assoc]
  rfl

private theorem scalar_read {base : Word} {inv : Invocation base} {s : Arm64.State}
    (state : Active inv s) (reg : s.readReg64 .x20 = (scalar inv.cpu).base) (i : Fin 256) :
    s.mem.canRead (scalarAddress s i) 8 = true := by
  rw [scalarAddress, reg]
  exact caller_region_read _ _ inv.scalarValid (state.read inv.scalarRead) _ _ (scalar_limb_fits i)

theorem mask_public {s t : Arm64.State} (i : Fin 256)
    (si : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (ti : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (sr : s.mem.canRead (scalarAddress s i) 8 = true)
    (tr : t.mem.canRead (scalarAddress t i) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (address : s.readReg64 .x20 = t.readReg64 .x20) :
    maskEvents s = maskEvents t := by
  rw [mask_trace s i si sr, mask_trace t i ti tr, pc, sp, scalarAddress, scalarAddress, address]

private theorem latch_trace (s : Arm64.State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    decodedEvents roundLatchCode s =
      [⟨s.pc, s.pc + 4, s.sp, s.sp, []⟩,
       ⟨s.pc + 4, if 0 < i.val then s.pc - 92 else s.pc + 8, s.sp, s.sp, []⟩] := by
  have result := (round_latch_effect s i counter).1
  let first := execute (.addSubImm .W64 .SUBS .x21 .x21 1 false) s
  have before : first.pc = s.pc + 4 ∧ first.sp = s.sp := ⟨rfl, rfl⟩
  have after : (runDecoded roundLatchCode s).sp = s.sp := by
    change (execute (.bCond .GE (-96#64)) first).sp = s.sp
    simp only [execute, Arm64.execInstWithSvc]
    split <;> rfl
  change ([⟨s.pc, first.pc, s.sp, first.sp, []⟩,
    ⟨first.pc, (runDecoded roundLatchCode s).pc, first.sp, (runDecoded roundLatchCode s).sp, []⟩] :
    List InstructionObservation) = _
  rw [result, after, before.1, before.2]
  rfl

private theorem double_public {base : Word} {a b : Invocation base} {s t : Arm64.State}
    (same : SamePublic a b) (activeS : Active a s) (activeT : Active b t)
    (left : s.pc = base + 160) (right : t.pc = base + 160) :
    prefixEvents doubleArguments doubleJump s = prefixEvents doubleArguments doubleJump t := by
  obtain ⟨_, _, ssp, _, st, spc⟩ := double_args_effect s
  obtain ⟨_, _, tsp, _, tt, tpc⟩ := double_args_effect t
  have pc := left.trans right.symm
  have sp := same.core activeS activeT
  have eqPC := spc.trans ((congrArg (· + 8) pc).trans tpc.symm)
  have eqSP := ssp.trans (sp.trans tsp.symm)
  have frame : PublicRegisters [] s t := ⟨pc, sp, by simp⟩
  have args := (paired_fragment double_preparation doubleArgs_public frame left activeS.loaded activeT.loaded
    (st.trans activeS.live) (tt.trans activeT.live) eqPC).1
  exact congrArg₂ (· ++ ·) args (congrArg (fun x => [x]) (branch_link_public _ eqPC eqSP))

private theorem add_public {base : Word} {a b : Invocation base} {s t : Arm64.State}
    (same : SamePublic a b) (activeS : Active a s) (activeT : Active b t)
    (left : s.pc = base + 172) (right : t.pc = base + 172) :
    prefixEvents addArguments addJump s = prefixEvents addArguments addJump t := by
  obtain ⟨_, _, _, ssp, _, st, spc⟩ := add_args_effect s
  obtain ⟨_, _, _, tsp, _, tt, tpc⟩ := add_args_effect t
  have pc := left.trans right.symm
  have sp := same.core activeS activeT
  have eqPC := spc.trans ((congrArg (· + 12) pc).trans tpc.symm)
  have eqSP := ssp.trans (sp.trans tsp.symm)
  have frame : PublicRegisters [] s t := ⟨pc, sp, by simp⟩
  have args := (paired_fragment add_preparation addArgs_public frame left activeS.loaded activeT.loaded
    (st.trans activeS.live) (tt.trans activeT.live) eqPC).1
  exact congrArg₂ (· ++ ·) args (congrArg (fun x => [x]) (branch_link_public _ eqPC eqSP))

private theorem double_child_public {base : Word} {a b : Invocation base} {s t : Arm64.State}
    (same : SamePublic a b) (left : DoubleReady a s) (right : DoubleReady b t) :
    Secp256k1PointDouble.ARM64.SamePublic (doubleInvocation left) (doubleInvocation right) := by
  have ptr : (accumulator a.cpu).base = (accumulator b.cpu).base := by
    simp only [local_base, same.stack]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (view _ s).sp = (view _ t).sp
    rw [view_sp, view_sp]
    exact same.core left.active right.active
  · exact congrArg Crypto.Baseline.Region.base left.viewDst |>.trans
      (ptr.trans (congrArg Crypto.Baseline.Region.base right.viewDst).symm)
  · exact congrArg Crypto.Baseline.Region.base left.viewSrc |>.trans
      (ptr.trans (congrArg Crypto.Baseline.Region.base right.viewSrc).symm)
  · exact left.lr.trans right.lr.symm

private theorem add_child_public {base : Word} {a b : Invocation base} {s t : Arm64.State}
    (same : SamePublic a b) (left : AddReady a s) (right : AddReady b t) :
    Secp256k1PointAdd.ARM64.SamePublic (addInvocation left) (addInvocation right) := by
  have ptr (slot : Local) : (localRegion a.cpu slot).base = (localRegion b.cpu slot).base := by
    simp only [local_base, same.stack]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (view _ s).sp = (view _ t).sp
    rw [view_sp, view_sp]
    exact same.core left.active right.active
  · exact congrArg Crypto.Baseline.Region.base left.viewDst |>.trans
      ((ptr .candidate).trans (congrArg Crypto.Baseline.Region.base right.viewDst).symm)
  · intro i
    have bound : (argumentRegion a.cpu i).base = (argumentRegion b.cpu i).base := by
      rw [argument_slot, argument_slot]
      exact ptr _
    exact congrArg Crypto.Baseline.Region.base (left.viewSrc i) |>.trans
      (bound.trans (congrArg Crypto.Baseline.Region.base (right.viewSrc i)).symm)
  · exact left.lr.trans right.lr.symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem RoundTrace.public {base : Word} {a b : Invocation base} {s t us ut : Arm64.State}
    {leftEvents rightEvents : List InstructionObservation} {i : Fin 256} (same : SamePublic a b)
    (left : RoundState a s (i.val + 1)) (right : RoundState b t (i.val + 1))
    (ls : RoundTrace (s := s) a i leftEvents us) (rs : RoundTrace (s := t) b i rightEvents ut) :
    leftEvents = rightEvents := by
  obtain ⟨ds, safter, dts, ats, dS, aS, hdS, haS, regsS, selectS, _, traceS⟩ := ls.phases
  obtain ⟨dt, tafter, dtt, att, dT, aT, hdT, haT, regsT, selectT, _, traceT⟩ := rs.phases
  have spc : s.pc = base + 160 := by simpa using left.pc
  have tpc : t.pc = base + 160 := by simpa using right.pc
  have front := double_public same left.active right.active spc tpc
  have middle := add_public same hdS.active hdT.active hdS.pc hdT.pc
  obtain ⟨_, sd⟩ := hdS.observed
  obtain ⟨_, td⟩ := hdT.observed
  obtain ⟨_, sa⟩ := haS.observed
  obtain ⟨_, ta⟩ := haT.observed
  have doubling := sd.public_trace (double_child_public same dS dT) td
  have adding := sa.public_trace (add_child_public same aS aT) ta
  have sc := regsS.scalar.trans left.scalar
  have tc := regsT.scalar.trans right.scalar
  have si : safter.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    rcases left.counter with h | h
    · exact regsS.counter.trans (by simpa using h)
    · omega
  have ti : tafter.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    rcases right.counter with h | h
    · exact regsT.counter.trans (by simpa using h)
    · omega
  have asmPC := haS.pc.trans haT.pc.symm
  have asmSP := same.core haS.active haT.active
  have mask := mask_public i si ti (scalar_read haS.active sc i) (scalar_read haT.active tc i)
    asmPC asmSP (sc.trans (same.scalar.trans tc.symm))
  have smask := (execute_mask a haS.active haS.pc i sc si (scalar_at_limb a haS.active sc i)).1
  have tmask := (execute_mask b haT.active haT.pc i tc ti (scalar_at_limb b haT.active tc i)).1
  have nextPC := smask.pc.trans ((congrArg (· + 28) asmPC).trans tmask.pc.symm)
  have nextSP := smask.stack.trans (asmSP.trans tmask.stack.symm)
  have selection := select_public selectS selectT nextPC nextSP 12 (by decide)
  have sdone := selectPrefix_effect _ _ selectS 12 (by decide)
  have tdone := selectPrefix_effect _ _ selectT 12 (by decide)
  have latchPC : (selectPrefix (runDecoded maskCode safter) 12).pc = (selectPrefix (runDecoded maskCode tafter) 12).pc := by
    rw [sdone.pc, tdone.pc, nextPC]
  have latchSP := sdone.stack.trans (nextSP.trans tdone.stack.symm)
  have latch : decodedEvents roundLatchCode (selectPrefix (runDecoded maskCode safter) 12) =
      decodedEvents roundLatchCode (selectPrefix (runDecoded maskCode tafter) 12) := by
    rw [latch_trace _ i (sdone.index.trans (smask.counter.trans si)),
      latch_trace _ i (tdone.index.trans (tmask.counter.trans ti)), latchPC, latchSP]
  rw [traceS, traceT, front, doubling, middle, adding, mask, selection, latch]

end Discv5.Imported.Secp256k1PointMul.ARM64
