import Proofs.Discv5PrefixEqualRISCV64Fetch
import Proofs.Discv5PrefixEqualRISCV64Execute
import Proofs.RISCV64LinuxRAMData
import Reference.Discv5PrefixEqual

namespace Discv5.Model.PrefixEqual.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem site_member (index : Fin 20) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

private def sequentialTarget (base : Address) (index : Fin 20) : Address :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

private def prepared (base : Address) (index : Fin 20) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

private theorem prepared_preserves (base : Address) (index : Fin 20) (s : Machine) :
    Preserves s (prepared base index s) :=
  update_preserves s .nextPC _ rfl

private theorem fetched_step {mapping : LinuxMapping} {initial before written : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 20) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [observe base (siteAt index) before] (put written .PC target) := by
  obtain ⟨compressed, landingPads⟩ := env.platform.profile before beforeProtected
  refine .next (siteAt index) (site_member index) atPC
    (fetch_site env.platform env.image env.valid env.aligned beforeProtected (site_member index) atPC)
    (decoded_with_extensions before compressed landingPads (site_member index)) ?_ (.done _)
  exact retire_site (site_member index) _ _ atPC handler next

private def advanced (base : Address) (index : Fin 20) (s : Machine) : Machine :=
  put (prepared base index s) .PC (sequentialTarget base index)

private def writeAdvanced (base : Address) (index : Fin 20) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

private def branchTo (base : Address) (index : Fin 20) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base index s) .nextPC target) .PC target

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : Replay base a x b) (next : Replay base b y c) :
    Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

/-- The proof records the frame of each actual fetched step separately. The
underlying machine relation itself contains no framing premise. -/
inductive FramedReplay (base : Address) : Machine → List Observation → Machine → Prop where
  | done (s : Machine) : FramedReplay base s [] s
  | next {s after final : Machine} {event : Observation} {tail : List Observation}
      (retired : Replay base s [event] after) (frame : Preserves s after)
      (rest : FramedReplay base after tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : FramedReplay base a x b) (next : FramedReplay base b y c) :
    FramedReplay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next retired frame _ ih => exact .next retired frame (ih next)

theorem FramedReplay.raw {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) : Replay base s trace final := by
  induction run with
  | done => exact .done _
  | next retired _ _ ih => exact retired.trans ih

private theorem write_advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 20) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (register : Register) (value : RegisterType register) (allowed : writable register = true)
    (notPC : .nextPC ≠ register)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) register value)) :
    let after := writeAdvanced base index before register value
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have next : (put (prepared base index before) register value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    rw [read_put_other _ _ _ _ notPC]
    exact read_put before .nextPC _
  have frame := (prepared_preserves base index before).trans
    ((update_preserves _ register value allowed).trans (update_preserves _ .PC (sequentialTarget base index) rfl))
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ next) frame (.done _), frame⟩

private theorem advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 20) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (prepared base index before)) :
    let after := advanced base index before
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans (update_preserves _ .PC (sequentialTarget base index) rfl)
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put before .nextPC _))
    frame (.done _), frame⟩

private theorem branch_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 20) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (target : Address)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) .nextPC target)) :
    let after := branchTo base index before target
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans
    ((update_preserves _ .nextPC target rfl).trans (update_preserves _ .PC target rfl))
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put _ .nextPC target))
    frame (.done _), frame⟩

private theorem readable_vmem {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (address : Address)
    (permitted : leaseA.Contains address ∨ leaseB.Contains address) :
    (vmem_read_addr (.Virtaddr address) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  obtain ⟨status, initialStatus, mprv⟩ := env.platform.status
  obtain ⟨mode, translated⟩ := env.platform.translation s same
  have statusKnown : s.regs.get? .mstatus = some status :=
    (same.registers .mstatus rfl).trans initialStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (same.registers .cur_privilege rfl).trans env.platform.user
  exact byte_vmem_from_RAM status mode statusKnown mprv user translated (env.platform.dataRAM s same address permitted)

private theorem vmem_from_register {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (register : regidx) (address : Address)
    (reads : (rX_bits register).run s = .ok address s)
    (permitted : leaseA.Contains address ∨ leaseB.Contains address) :
    (vmem_read register 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  have source : (get_transformed_data_addr register 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      BitVec.add_zero, env.platform.addressUnmasked s same address permitted]
  have mappedRead := readable_vmem env same address permitted
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

private theorem vmem_left {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (address : Address) (known : s.regs.get? .x10 = some address)
    (permitted : leaseA.Contains address ∨ leaseB.Contains address) :
    (vmem_read (r 10) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  apply vmem_from_register env same _ address _ permitted
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 address known]

private theorem vmem_right {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (address : Address) (known : s.regs.get? .x11 = some address)
    (permitted : leaseA.Contains address ∨ leaseB.Contains address) :
    (vmem_read (r 11) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
  apply vmem_from_register env same _ address _ permitted
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address known]

private theorem sequential_pc (base : Address) (source destination : Fin 20)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    sequentialTarget base source = sitePC base destination := by
  rw [sequentialTarget, sitePC, sitePC, address_offset, adjacent]

private theorem written_pc (base : Address) (source destination : Fin 20) (s : Machine) (reg : Register)
    (value : RegisterType reg)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (writeAdvanced base source s reg value).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem advanced_pc (base : Address) (source destination : Fin 20) (s : Machine)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (advanced base source s).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem ReplayEnvironment.even {mapping : LinuxMapping} {initial : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB) :
    base.toNat % 2 = 0 := by
  have aligned := env.aligned
  change base.toNat % 4 = 0 at aligned
  omega

private theorem exit_address (base : Address) :
    sitePC base 2 + 26#64 = sitePC base 11 := by
  change base + 4#64 + 26#64 = base + 30#64
  rw [BitVec.add_assoc]
  rfl

private theorem back_address (base : Address) :
    sitePC base 10 - 24#64 = sitePC base 2 := by
  change base + 28#64 - 24#64 = base + 4#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem round_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 2))
    (a b n acc : Address) (knownA : s.regs.get? .x10 = some a)
    (knownB : s.regs.get? .x11 = some b) (knownN : s.regs.get? .x12 = some n)
    (knownAcc : s.regs.get? .x6 = some acc) (knownLimit : s.regs.get? .x5 = some 8#64) (full : 8 ≤ n.toNat)
    (grantA : leaseA.Contains a ∨ leaseB.Contains a) (grantB : leaseA.Contains b ∨ leaseB.Contains b) :
    ∃ final, FramedReplay base s (roundTrace base a b) final ∧ Preserves s final ∧
      final.regs.get? .PC = some (sitePC base 2) ∧
      final.regs.get? .x10 = some (a + 1#64) ∧ final.regs.get? .x11 = some (b + 1#64) ∧
      final.regs.get? .x12 = some (n - 8#64) ∧ final.regs.get? .x5 = some 8#64 ∧
      final.regs.get? .x6 = some (acc ||| ((mapping.byteAt a).zeroExtend 64 ^^^ (mapping.byteAt b).zeroExtend 64)) := by
  let ba := (mapping.byteAt a).zeroExtend 64
  let bb := (mapping.byteAt b).zeroExtend 64
  let checked := advanced base 2 s
  let readA := writeAdvanced base 3 checked .x13 ba
  let readB := writeAdvanced base 4 readA .x14 bb
  let differ := writeAdvanced base 5 readB .x13 (ba ^^^ bb)
  let merge := writeAdvanced base 6 differ .x6 (acc ||| (ba ^^^ bb))
  let incA := writeAdvanced base 7 merge .x10 (a + 1#64)
  let incB := writeAdvanced base 8 incA .x11 (b + 1#64)
  let dec := writeAdvanced base 9 incB .x12 (n - 8#64)
  let final := branchTo base 10 dec (sitePC base 2)
  have exitAligned : Sail.BitVec.access (sitePC base 2 + 26#64) 0 = 0#1 := by
    rw [exit_address]
    exact aligned_offset base env.even 30 (by decide)
  have headPrepared := same.trans (prepared_preserves base 2 s)
  have test := run_branch_low (prepared base 2 s) (sitePC base 2) n
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atHead)
    ((read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans knownN)
    ((read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans knownLimit)
    exitAligned (env.platform.profile _ headPrepared).1
  rw [if_neg (by omega : ¬ n.toNat < 8)] at test
  obtain ⟨guardRun, guardFrame⟩ := advance_step env 2 same atHead test

  have checkedSame : Preserves initial checked := same.trans guardFrame
  have checkedA : checked.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [checked, advanced, prepared, read_put_other, knownA]
  have preparedA : (prepared base 3 checked).regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [prepared, read_put_other, checkedA]
  obtain ⟨leftRun, leftFrame⟩ := write_advance_step env 3 checkedSame (advanced_pc base 2 3 s (by decide))
    .x13 ba rfl (by decide) (run_load_left _ _
      (vmem_left env (checkedSame.trans (prepared_preserves base 3 checked)) a preparedA grantA))

  have readASame : Preserves initial readA := checkedSame.trans leftFrame
  have readAB : readA.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only
      [readA, writeAdvanced, checked, advanced, prepared, read_put_other, knownB]
  have preparedB : (prepared base 4 readA).regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [prepared, read_put_other, readAB]
  obtain ⟨rightRun, rightFrame⟩ := write_advance_step env 4 readASame
    (written_pc base 3 4 checked .x13 ba (by decide)) .x14 bb rfl (by decide)
    (run_load_right _ _
      (vmem_right env (readASame.trans (prepared_preserves base 4 readA)) b preparedB grantB))

  have readBSame : Preserves initial readB := readASame.trans rightFrame
  have leftByte : (prepared base 5 readB).regs.get? .x13 = some ba := by
    simp (config := {decide := true}) only [prepared, readB, readA, writeAdvanced, read_put_other, read_put]
  have rightByte : (prepared base 5 readB).regs.get? .x14 = some bb := by
    simp (config := {decide := true}) only [prepared, readB, writeAdvanced, read_put_other, read_put]
  obtain ⟨xorRun, xorFrame⟩ := write_advance_step env 5 readBSame
    (written_pc base 4 5 readA .x14 bb (by decide)) .x13 (ba ^^^ bb) rfl (by decide)
    (run_xor _ _ _ leftByte rightByte)

  have differSame : Preserves initial differ := readBSame.trans xorFrame
  have old : (prepared base 6 differ).regs.get? .x6 = some acc := by
    simp (config := {decide := true}) only
      [prepared, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownAcc]
  have xorValue : (prepared base 6 differ).regs.get? .x13 = some (ba ^^^ bb) := by
    simp (config := {decide := true}) only [prepared, differ, writeAdvanced, read_put_other, read_put]
  obtain ⟨orRun, orFrame⟩ := write_advance_step env 6 differSame
    (written_pc base 5 6 readB .x13 (ba ^^^ bb) (by decide)) .x6 (acc ||| (ba ^^^ bb)) rfl (by decide)
    (run_or _ _ _ old xorValue)

  have mergeSame : Preserves initial merge := differSame.trans orFrame
  have leftPointer : (prepared base 7 merge).regs.get? .x10 = some a := by
    simp (config := {decide := true}) only
      [prepared, merge, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownA]
  obtain ⟨incLeftRun, incLeftFrame⟩ := write_advance_step env 7 mergeSame
    (written_pc base 6 7 differ .x6 (acc ||| (ba ^^^ bb)) (by decide)) .x10 (a + 1#64) rfl (by decide)
    (run_inc_left _ _ leftPointer)

  have incASame : Preserves initial incA := mergeSame.trans incLeftFrame
  have rightPointer : (prepared base 8 incA).regs.get? .x11 = some b := by
    simp (config := {decide := true}) only
      [prepared, incA, merge, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownB]
  obtain ⟨incRightRun, incRightFrame⟩ := write_advance_step env 8 incASame
    (written_pc base 7 8 merge .x10 (a + 1#64) (by decide)) .x11 (b + 1#64) rfl (by decide)
    (run_inc_right _ _ rightPointer)

  have incBSame : Preserves initial incB := incASame.trans incRightFrame
  have oldCount : (prepared base 9 incB).regs.get? .x12 = some n := by
    simp (config := {decide := true}) only
      [prepared, incB, incA, merge, differ, readB, readA, checked, advanced, writeAdvanced,
        read_put_other, knownN]
  obtain ⟨decRun, decFrame⟩ := write_advance_step env 9 incBSame
    (written_pc base 8 9 incA .x11 (b + 1#64) (by decide)) .x12 (n - 8#64) rfl (by decide)
    (run_decrement _ _ oldCount)

  have decSame : Preserves initial dec := incBSame.trans decFrame
  have decPC : dec.regs.get? .PC = some (sitePC base 10) :=
    written_pc base 9 10 incB .x12 (n - 8#64) (by decide)
  have headAligned : Sail.BitVec.access (sitePC base 10 - 24#64) 0 = 0#1 := by
    rw [back_address]
    exact aligned_offset base env.even 4 (by decide)
  have jump := run_back (prepared base 10 dec) (sitePC base 10) (sequentialTarget base 10)
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans decPC)
    (read_put _ .nextPC _) headAligned
    (env.platform.profile _ (decSame.trans (prepared_preserves base 10 dec))).1
  rw [back_address] at jump
  obtain ⟨backRun, backFrame⟩ := branch_step env 10 decSame decPC (sitePC base 2) jump

  have assembled := guardRun.trans (leftRun.trans (rightRun.trans (xorRun.trans (orRun.trans
    (incLeftRun.trans (incRightRun.trans (decRun.trans backRun)))))))
  have leftAddress : left checked = a := by simp [left, checkedA]
  have rightAddress : right readA = b := by simp [right, readAB]
  change FramedReplay base s
    [observationAt base (siteAt 2) none, observationAt base (siteAt 3) (some (left checked)),
     observationAt base (siteAt 4) (some (right readA)), observationAt base (siteAt 5) none,
     observationAt base (siteAt 6) none, observationAt base (siteAt 7) none,
     observationAt base (siteAt 8) none, observationAt base (siteAt 9) none,
     observationAt base (siteAt 10) none] final at assembled
  rw [leftAddress, rightAddress] at assembled
  refine ⟨final, assembled, guardFrame.trans (leftFrame.trans (rightFrame.trans
    (xorFrame.trans (orFrame.trans (incLeftFrame.trans (incRightFrame.trans
      (decFrame.trans backFrame))))))), read_put _ .PC _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only
      [final, branchTo, prepared, dec, incB, incA, merge, differ, readB, readA, checked,
        advanced, writeAdvanced, read_put_other, read_put, knownLimit]
    <;> rfl

private theorem finish_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atFinish : s.regs.get? .PC = some (sitePC base 18))
    (acc returnAddress : Address)
    (knownAcc : s.regs.get? .x6 = some acc) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s [observationAt base (siteAt 18) none, observationAt base (siteAt 19) none] final ∧
      Preserves s final ∧ final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (if acc = 0#64 then 1#64 else 0#64) := by
  let value : Address := if acc = 0#64 then 1#64 else 0#64
  let result := writeAdvanced base 18 s .x10 value
  let final := branchTo base 19 result returnAddress
  have preparedAcc : (prepared base 18 s).regs.get? .x6 = some acc := by
    simp (config := {decide := true}) only [prepared, read_put_other, knownAcc]
  obtain ⟨resultRun, resultFrame⟩ := write_advance_step env 18 same
    atFinish .x10 value rfl (by decide) (run_result _ _ preparedAcc)
  have resultSame : Preserves initial result := same.trans resultFrame
  have ready := resultSame.trans (prepared_preserves base 19 result)
  have atLink : (prepared base 19 result).regs.get? .x1 = some returnAddress :=
    (ready.registers .x1 rfl).trans knownLink
  obtain ⟨compressed, landingPads⟩ := env.platform.profile _ ready
  have ret := run_return (prepared base 19 result) returnAddress (sequentialTarget base 19)
    atLink (read_put _ .nextPC _) returnEven compressed landingPads
  obtain ⟨returnRun, returnFrame⟩ := branch_step env 19 resultSame
    (written_pc base 18 19 s .x10 value (by decide)) returnAddress ret
  refine ⟨final, resultRun.trans returnRun,
    resultFrame.trans returnFrame, read_put _ .PC _, ?_⟩
  simp (config := {decide := true}) only [final, result, branchTo, writeAdvanced, prepared, read_put_other, read_put]
  rfl

def maskedDifference (mapping : LinuxMapping) (a b n : Address) : Address :=
  ((mapping.byteAt a).zeroExtend 64 ^^^ (mapping.byteAt b).zeroExtend 64) >>> ((8#64 - n).toNat % 64)

private theorem remainder_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 12))
    (a b n acc : Address) (knownA : s.regs.get? .x10 = some a)
    (knownB : s.regs.get? .x11 = some b) (knownN : s.regs.get? .x12 = some n)
    (knownAcc : s.regs.get? .x6 = some acc) (knownLimit : s.regs.get? .x5 = some 8#64)
    (grantA : leaseA.Contains a ∨ leaseB.Contains a) (grantB : leaseA.Contains b ∨ leaseB.Contains b) :
    ∃ final, FramedReplay base s (remainderTrace base a b) final ∧ Preserves s final ∧
      final.regs.get? .PC = some (sitePC base 18) ∧
      final.regs.get? .x6 = some (acc ||| maskedDifference mapping a b n) := by
  let ba := (mapping.byteAt a).zeroExtend 64
  let bb := (mapping.byteAt b).zeroExtend 64
  let readA := writeAdvanced base 12 s .x13 ba
  let readB := writeAdvanced base 13 readA .x14 bb
  let difference := writeAdvanced base 14 readB .x13 (ba ^^^ bb)
  let shift := writeAdvanced base 15 difference .x15 (8#64 - n)
  let mask := writeAdvanced base 16 shift .x13 (maskedDifference mapping a b n)
  let final := writeAdvanced base 17 mask .x6 (acc ||| maskedDifference mapping a b n)
  have preparedA : (prepared base 12 s).regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [prepared, read_put_other, knownA]
  obtain ⟨leftRun, leftFrame⟩ := write_advance_step env 12 same atHead
    .x13 ba rfl (by decide) (run_load_left _ _
      (vmem_left env (same.trans (prepared_preserves base 12 s)) a preparedA grantA))
  have readASame : Preserves initial readA := same.trans leftFrame
  have readAB : readA.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [readA, writeAdvanced, prepared, read_put_other, knownB]
  have preparedB : (prepared base 13 readA).regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [prepared, read_put_other, readAB]
  obtain ⟨rightRun, rightFrame⟩ := write_advance_step env 13 readASame
    (written_pc base 12 13 s .x13 ba (by decide)) .x14 bb rfl (by decide)
    (run_load_right _ _
      (vmem_right env (readASame.trans (prepared_preserves base 13 readA)) b preparedB grantB))
  have readBSame : Preserves initial readB := readASame.trans rightFrame
  have byteA : (prepared base 14 readB).regs.get? .x13 = some ba := by
    simp (config := {decide := true}) only [prepared, readB, readA, writeAdvanced, read_put_other, read_put]
  have byteB : (prepared base 14 readB).regs.get? .x14 = some bb := by
    simp (config := {decide := true}) only [prepared, readB, writeAdvanced, read_put_other, read_put]
  obtain ⟨xorRun, xorFrame⟩ := write_advance_step env 14 readBSame
    (written_pc base 13 14 readA .x14 bb (by decide)) .x13 (ba ^^^ bb) rfl (by decide)
    (run_xor _ _ _ byteA byteB)
  have differSame : Preserves initial difference := readBSame.trans xorFrame
  have knownCount : (prepared base 15 difference).regs.get? .x12 = some n := by
    simp (config := {decide := true}) only
      [prepared, difference, readB, readA, writeAdvanced, read_put_other, knownN]
  have knownThreshold : (prepared base 15 difference).regs.get? .x5 = some 8#64 := by
    simp (config := {decide := true}) only
      [prepared, difference, readB, readA, writeAdvanced, read_put_other, knownLimit]
  obtain ⟨subRun, subFrame⟩ := write_advance_step env 15 differSame
    (written_pc base 14 15 readB .x13 (ba ^^^ bb) (by decide)) .x15 (8#64 - n) rfl (by decide)
    (run_sub_count _ _ knownCount knownThreshold)
  have shiftSame : Preserves initial shift := differSame.trans subFrame
  have knownShift : (prepared base 16 shift).regs.get? .x15 = some (8#64 - n) := by
    simp (config := {decide := true}) only [prepared, shift, writeAdvanced, read_put_other, read_put]
  have knownDiff : (prepared base 16 shift).regs.get? .x13 = some (ba ^^^ bb) := by
    simp (config := {decide := true}) only
      [prepared, shift, difference, writeAdvanced, read_put_other, read_put]
  obtain ⟨maskRun, maskFrame⟩ := write_advance_step env 16 shiftSame
    (written_pc base 15 16 difference .x15 (8#64 - n) (by decide))
    .x13 (maskedDifference mapping a b n) rfl (by decide) (run_srl _ _ _ knownShift knownDiff)
  have maskSame : Preserves initial mask := shiftSame.trans maskFrame
  have knownOld : (prepared base 17 mask).regs.get? .x6 = some acc := by
    simp (config := {decide := true}) only
      [prepared, mask, shift, difference, readB, readA, writeAdvanced, read_put_other, knownAcc]
  have knownMask : (prepared base 17 mask).regs.get? .x13 = some (maskedDifference mapping a b n) := by
    simp (config := {decide := true}) only [prepared, mask, writeAdvanced, read_put_other, read_put]
  obtain ⟨orRun, orFrame⟩ := write_advance_step env 17 maskSame
    (written_pc base 16 17 shift .x13 (maskedDifference mapping a b n) (by decide))
    .x6 (acc ||| maskedDifference mapping a b n) rfl (by decide) (run_or _ _ _ knownOld knownMask)
  have path := leftRun.trans (rightRun.trans (xorRun.trans (subRun.trans (maskRun.trans orRun))))
  have leftAddress : left s = a := by simp [left, knownA]
  have rightAddress : right readA = b := by simp [right, readAB]
  change FramedReplay base s
    [observationAt base (siteAt 12) (some (left s)), observationAt base (siteAt 13) (some (right readA)),
      observationAt base (siteAt 14) none, observationAt base (siteAt 15) none,
      observationAt base (siteAt 16) none, observationAt base (siteAt 17) none] final at path
  rw [leftAddress, rightAddress] at path
  refine ⟨final, path, leftFrame.trans (rightFrame.trans (xorFrame.trans (subFrame.trans
    (maskFrame.trans orFrame)))), written_pc base 17 18 mask .x6 _ (by decide), ?_⟩
  simp (config := {decide := true}) only [final, writeAdvanced, read_put_other, read_put]

private theorem tail_destination (base : Address) :
    sitePC base 11 + 24#64 = sitePC base 18 := by
  change base + 30#64 + 24#64 = base + 54#64
  rw [BitVec.add_assoc]
  rfl

private theorem return_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 2))
    (a b n acc returnAddress : Address) (knownA : s.regs.get? .x10 = some a)
    (knownB : s.regs.get? .x11 = some b) (knownN : s.regs.get? .x12 = some n)
    (knownAcc : s.regs.get? .x6 = some acc) (knownLimit : s.regs.get? .x5 = some 8#64)
    (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1)
    (small : n.toNat < 8) (readable : readableTail a b (if n = 0#64 then 0 else 1) leaseA leaseB) :
    ∃ final, FramedReplay base s (returnTrace base a b (n != 0#64)) final ∧ Preserves s final ∧
      final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (if (acc ||| (if n = 0#64 then 0 else maskedDifference mapping a b n)) = 0#64 then 1#64 else 0#64) := by
  let checked := branchTo base 2 s (sitePC base 11)
  have exitAligned : Sail.BitVec.access (sitePC base 2 + 26#64) 0 = 0#1 := by
    rw [exit_address]
    exact aligned_offset base env.even 30 (by decide)
  have first := run_branch_low (prepared base 2 s) (sitePC base 2) n
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atHead)
    ((read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans knownN)
    ((read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans knownLimit)
    exitAligned (env.platform.profile _ (same.trans (prepared_preserves base 2 s))).1
  rw [if_pos small, exit_address] at first
  obtain ⟨firstRun, firstFrame⟩ := branch_step env 2 same atHead (sitePC base 11) first
  have checkedSame : Preserves initial checked := same.trans firstFrame
  have atChecked : checked.regs.get? .PC = some (sitePC base 11) := read_put _ .PC _
  have atCount : (prepared base 11 checked).regs.get? .x12 = some n := by
    simp (config := {decide := true}) only [prepared, checked, branchTo, read_put_other, knownN]
  have alignedTail : Sail.BitVec.access (sitePC base 11 + 24#64) 0 = 0#1 := by
    rw [tail_destination]
    exact aligned_offset base env.even 54 (by decide)
  have second := run_branch_zero (prepared base 11 checked) (sitePC base 11) n
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atChecked)
    atCount alignedTail (env.platform.profile _ (checkedSame.trans (prepared_preserves base 11 checked))).1
  by_cases empty : n = 0#64
  · let finish := branchTo base 11 checked (sitePC base 18)
    rw [if_pos empty, tail_destination] at second
    obtain ⟨secondRun, secondFrame⟩ := branch_step env 11 checkedSame atChecked (sitePC base 18) second
    have finishAcc : finish.regs.get? .x6 = some acc := by
      simp (config := {decide := true}) only [finish, checked, branchTo, prepared, read_put_other, knownAcc]
    obtain ⟨final, tail, frame, returned, result⟩ := finish_replay env
      (checkedSame.trans secondFrame) (read_put _ .PC (sitePC base 18)) acc returnAddress
      finishAcc knownLink returnEven
    refine ⟨final, ?_, firstFrame.trans (secondFrame.trans frame), returned, ?_⟩
    · simpa [returnTrace, empty] using firstRun.trans (secondRun.trans tail)
    · simpa [empty] using result
  · let rest := advanced base 11 checked
    rw [if_neg empty] at second
    obtain ⟨secondRun, secondFrame⟩ := advance_step env 11 checkedSame atChecked second
    have restA : rest.regs.get? .x10 = some a := by
      simp (config := {decide := true}) only [rest, advanced, checked, branchTo, prepared, read_put_other, knownA]
    have restB : rest.regs.get? .x11 = some b := by
      simp (config := {decide := true}) only [rest, advanced, checked, branchTo, prepared, read_put_other, knownB]
    have restN : rest.regs.get? .x12 = some n := by
      simp (config := {decide := true}) only [rest, advanced, checked, branchTo, prepared, read_put_other, knownN]
    have restAcc : rest.regs.get? .x6 = some acc := by
      simp (config := {decide := true}) only [rest, advanced, checked, branchTo, prepared, read_put_other, knownAcc]
    have restLimit : rest.regs.get? .x5 = some 8#64 := by
      simp (config := {decide := true}) only [rest, advanced, checked, branchTo, prepared, read_put_other, knownLimit]
    have access := readable 0 (by simp [empty])
    have restSame := checkedSame.trans secondFrame
    obtain ⟨finish, tail, tailFrame, atFinish, finishAcc⟩ :=
      remainder_replay env restSame (advanced_pc base 11 12 checked (by decide))
        a b n acc restA restB restN restAcc restLimit (by simpa using access.1) (by simpa using access.2)
    obtain ⟨final, ending, frame, returned, result⟩ := finish_replay env (restSame.trans tailFrame) atFinish
      (acc ||| maskedDifference mapping a b n) returnAddress finishAcc knownLink returnEven
    refine ⟨final, ?_, firstFrame.trans (secondFrame.trans (tailFrame.trans frame)), returned, ?_⟩
    · simpa [returnTrace, empty, List.append_assoc] using firstRun.trans (secondRun.trans (tail.trans ending))
    · simpa [empty] using result

def sameBytes (mapping : LinuxMapping) (a b : Address) (n : Nat) : Prop :=
  ∀ i < n, mapping.byteAt (a + BitVec.ofNat 64 i) = mapping.byteAt (b + BitVec.ofNat 64 i)

private theorem moreBytes (mapping : LinuxMapping) (a b : Address) (n : Nat) :
    sameBytes mapping a b (n + 1) ↔
      mapping.byteAt a = mapping.byteAt b ∧ sameBytes mapping (a + 1#64) (b + 1#64) n := by
  constructor
  · intro all
    refine ⟨by simpa using all 0 (by omega), fun i inside => ?_⟩
    rw [address_offset, address_offset]
    simpa only [Nat.add_comm 1 i] using all (i + 1) (by omega)
  · rintro ⟨head, tail⟩ i inside
    cases i with
    | zero => simpa using head
    | succ i =>
      have pair := tail i (by omega)
      change mapping.byteAt (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) =
        mapping.byteAt (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) at pair
      simpa only [address_offset, Nat.add_comm 1 i] using pair

private theorem extend_eq (a b : BitVec 8) : a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro equal
    have truncated := congrArg (BitVec.setWidth 8) equal
    simpa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8))] using truncated
  · exact congrArg (BitVec.zeroExtend 64)

def tailEqual (mapping : LinuxMapping) (a b : Address) (rest : Nat) : Prop :=
  rest = 0 ∨ mapping.byteAt a >>> (8 - rest) = mapping.byteAt b >>> (8 - rest)

private theorem masked_clear (mapping : LinuxMapping) (a b n : Address) (small : n.toNat < 8) :
    maskedDifference mapping a b n = 0#64 ↔
      mapping.byteAt a >>> (8 - n.toNat) = mapping.byteAt b >>> (8 - n.toNat) := by
  have shift : (8#64 - n).toNat % 64 = 8 - n.toNat := by
    rw [BitVec.toNat_sub_of_le]
    · change (8 - n.toNat) % 64 = 8 - n.toNat
      omega
    · exact Nat.le_of_lt small
  unfold maskedDifference
  rw [shift]
  simp only [BitVec.zeroExtend_eq_setWidth, ← BitVec.setWidth_xor,
    ← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 64)]
  rw [show (0#64) = (0#8).zeroExtend 64 from rfl, extend_eq,
    BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff]

def dataMatches (mapping : LinuxMapping) (a b : Address) (full rest : Nat) : Prop :=
  sameBytes mapping a b full ∧
    tailEqual mapping (a + BitVec.ofNat 64 full) (b + BitVec.ofNat 64 full) rest

private noncomputable def loopResult (mapping : LinuxMapping) (a b : Address) (full rest : Nat)
    (acc : Address) : Address :=
  @ite _ (acc = 0#64 ∧ dataMatches mapping a b full rest) (Classical.propDecidable _) 1#64 0#64

private theorem loop_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (full rest : Nat) (restSmall : rest < 8)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 2))
    (a b n acc : Address) (knownA : s.regs.get? .x10 = some a) (knownB : s.regs.get? .x11 = some b)
    (knownN : s.regs.get? .x12 = some n) (knownAcc : s.regs.get? .x6 = some acc)
    (knownLimit : s.regs.get? .x5 = some 8#64)
    (nNat : n.toNat = 8 * full + rest)
    (readable : readableTail a b (full + if rest = 0 then 0 else 1) leaseA leaseB)
    (returnAddress : Address) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (loopTrace base a b (rest != 0) full) final ∧ Preserves s final ∧
      final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (loopResult mapping a b full rest acc) := by
  induction full generalizing s a b n acc with
  | zero =>
    have eq : n.toNat = rest := by simpa using nNat
    have zeroIff : n = 0#64 ↔ rest = 0 := by
      rw [BitVec.toNat_eq, eq]
      rfl
    obtain ⟨final, run, frame, returned, result⟩ :=
      return_replay env same atHead a b n acc returnAddress knownA knownB knownN knownAcc
        knownLimit knownLink returnEven (eq ▸ restSmall) (by simpa only [zeroIff, Nat.zero_add] using readable)
    have equivalence : (acc ||| (if n = 0#64 then 0 else maskedDifference mapping a b n)) = 0#64 ↔
        acc = 0#64 ∧ dataMatches mapping a b 0 rest := by
      by_cases empty : rest = 0
      · simp [zeroIff, empty, dataMatches, sameBytes, tailEqual]
      · rw [if_neg (fun z => empty (zeroIff.mp z)), BitVec.or_eq_zero_iff,
          masked_clear mapping a b n (eq ▸ restSmall), eq]
        simp [dataMatches, sameBytes, tailEqual, empty]
    have extraEq : (n != 0#64) = (rest != 0) := by
      have comparison : (n == 0#64) = (rest == 0) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [beq_iff_eq] using zeroIff
      exact congrArg Bool.not comparison
    refine ⟨final, ?_, frame, returned, result.trans (congrArg some ?_)⟩
    · simpa [loopTrace, extraEq] using run
    · unfold loopResult
      by_cases equal : acc = 0#64 ∧ dataMatches mapping a b 0 rest
      · rw [if_pos (equivalence.mpr equal), if_pos equal]
      · rw [if_neg (fun h => equal (equivalence.mp h)), if_neg equal]
  | succ k ih =>
    have fullByte : 8 ≤ n.toNat := by omega
    obtain ⟨allowedLeft, allowedRight⟩ := readable 0 (by omega)
    have leftGrant : leaseA.Contains a ∨ leaseB.Contains a := by simpa using allowedLeft
    have rightGrant : leaseA.Contains b ∨ leaseB.Contains b := by simpa using allowedRight
    obtain ⟨next, round, headFrame, atNext, nextA, nextB, nextN, nextLimit, nextAcc⟩ :=
      round_replay env same atHead a b n acc knownA knownB knownN knownAcc knownLimit fullByte leftGrant rightGrant
    have decreased : (n - 8#64).toNat = 8 * k + rest := by
      rw [BitVec.toNat_sub_of_le]
      · change n.toNat - 8 = _
        omega
      · exact fullByte
    have readableRest : readableTail (a + 1#64) (b + 1#64)
        (k + if rest = 0 then 0 else 1) leaseA leaseB := by
      intro i inside
      have old := readable (i + 1) (by omega)
      change
        (leaseA.Contains (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ∨
          leaseB.Contains (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) ∧
        (leaseA.Contains (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ∨
          leaseB.Contains (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
      simpa only [address_offset, Nat.add_comm 1 i] using old
    obtain ⟨final, tail, tailFrame, returned, result⟩ :=
      ih (same.trans headFrame) atNext _ _ _ _ nextA nextB nextN nextAcc nextLimit decreased readableRest
    refine ⟨final, round.trans tail, headFrame.trans tailFrame, returned, ?_⟩
    let nextAccValue := acc ||| ((mapping.byteAt a).zeroExtend 64 ^^^ (mapping.byteAt b).zeroExtend 64)
    have zeroIff : nextAccValue = 0#64 ↔ acc = 0#64 ∧ mapping.byteAt a = mapping.byteAt b := by
      unfold nextAccValue
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, extend_eq]
    have test :
        (nextAccValue = 0#64 ∧ dataMatches mapping (a + 1#64) (b + 1#64) k rest) ↔
          (acc = 0#64 ∧ dataMatches mapping a b (k + 1) rest) := by
      unfold dataMatches
      rw [zeroIff, moreBytes]
      change ((_ ∧ _) ∧ _ ∧ tailEqual mapping
        (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 k)
        (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 k) rest) ↔ _
      rw [address_offset, address_offset, Nat.add_comm 1 k]
      constructor <;> rintro ⟨x, y, z⟩
      · exact ⟨x.1, ⟨x.2, y⟩, z⟩
      · exact ⟨⟨x, y.1⟩, y.2, z⟩
    have valueEq : loopResult mapping (a + 1#64) (b + 1#64) k rest nextAccValue =
        loopResult mapping a b (k + 1) rest acc := by
      unfold loopResult
      by_cases equal : acc = 0#64 ∧ dataMatches mapping a b (k + 1) rest
      · rw [if_pos equal, if_pos (test.mpr equal)]
      · rw [if_neg equal, if_neg (fun yes => equal (test.mp yes))]
    exact result.trans (congrArg some valueEq)

/-- The entire call follows the live fetched bytes and returns the bit-prefix reference. -/
theorem replay_call {mapping : LinuxMapping} {initial : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (entryPC : initial.regs.get? .PC = some base)
    (a b n returnAddress : Address) (knownA : initial.regs.get? .x10 = some a)
    (knownB : initial.regs.get? .x11 = some b) (knownN : initial.regs.get? .x12 = some n)
    (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1)
    (readable : readableTail a b (Reference.prefixBytes n.toNat) leaseA leaseB) :
    ∃ final, FramedReplay base initial (callTrace base a b n.toNat) final ∧
      Preserves initial final ∧ final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (Reference.prefixEqual
        (fun i => mapping.byteAt (a + BitVec.ofNat 64 i))
        (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) n.toNat) := by
  let limit := writeAdvanced base 0 initial .x5 8#64
  let start := writeAdvanced base 1 limit .x6 0#64
  have atEntry : initial.regs.get? .PC = some (sitePC base 0) := by
    change initial.regs.get? .PC = some (base + 0#64)
    simpa using entryPC
  obtain ⟨limitRun, limitFrame⟩ := write_advance_step env 0 (Preserves.refl initial) atEntry
    .x5 8#64 rfl (by decide) (run_limit _)
  obtain ⟨setupRun, setupFrame⟩ := write_advance_step env 1 limitFrame
    (written_pc base 0 1 initial .x5 8#64 (by decide)) .x6 0#64 rfl (by decide) (run_clear _)
  have startA : start.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [start, limit, writeAdvanced, prepared, read_put_other, knownA]
  have startB : start.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [start, limit, writeAdvanced, prepared, read_put_other, knownB]
  have startN : start.regs.get? .x12 = some n := by
    simp (config := {decide := true}) only [start, limit, writeAdvanced, prepared, read_put_other, knownN]
  have startAcc : start.regs.get? .x6 = some 0#64 := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, read_put]
  have startLimit : start.regs.get? .x5 = some 8#64 := by
    simp (config := {decide := true}) only [start, limit, writeAdvanced, prepared, read_put_other, read_put]
  obtain ⟨final, tail, frame, returned, result⟩ := loop_replay env (n.toNat / 8) (n.toNat % 8)
    (Nat.mod_lt _ (by decide)) (limitFrame.trans setupFrame)
    (written_pc base 1 2 limit .x6 0#64 (by decide)) a b n 0#64 startA startB startN startAcc startLimit
    (by omega) readable returnAddress knownLink returnEven
  refine ⟨final, limitRun.trans (setupRun.trans tail), limitFrame.trans (setupFrame.trans frame), returned, ?_⟩
  apply result.trans
  apply congrArg some
  have condition : (0#64 = 0#64 ∧ dataMatches mapping a b (n.toNat / 8) (n.toNat % 8)) ↔
      Reference.prefixEqual (fun i => mapping.byteAt (a + BitVec.ofNat 64 i))
        (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) n.toNat = 1#64 := by
    change _ ↔ Reference.prefixEqual _ _ _ = 1
    rw [Reference.prefixEqual_eq_one_iff]
    simp [dataMatches, sameBytes, tailEqual]
  unfold loopResult
  rw [propext condition]
  unfold Reference.prefixEqual
  split <;> simp

private theorem encoding_eq {a b : Encoding} (same : fetchResult a = fetchResult b) : a = b := by
  cases a <;> cases b <;> simp [fetchResult] at same ⊢ <;> exact same

private theorem observations_match {base : Address} {s : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (address : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset)
    (encoding : a.encoding = b.encoding) (instructionEq : a.instr = b.instr) :
    observe base a s = observe base b s := by
  have scalar : a.scalar = b.scalar := by
    have leftShape := scalar_at ma
    have rightShape := scalar_at mb
    rw [encoding] at leftShape
    cases kind : b.encoding with
    | base =>
      rw [kind] at leftShape rightShape
      exact leftShape.symm.trans (instructionEq.trans rightShape)
    | compressed =>
      rw [kind] at leftShape rightShape
      rw [instructionEq, rightShape] at leftShape
      exact ExecutionResult.ExecuteAs.inj (Option.some.inj leftShape).symm
  simp only [observe, observationAt, address, encoding, scalar]

private theorem retire_matches {base : Address} {s leftAfter rightAfter : Machine} {a b : Site}
    (ma : a ∈ sites) (mb : b ∈ sites)
    (pcA : s.regs.get? .PC = some (base + BitVec.ofNat 64 a.offset))
    (pcB : s.regs.get? .PC = some (base + BitVec.ofNat 64 b.offset))
    (fetchA : (fetch ()).run s = .ok (fetchResult a.encoding) s)
    (fetchB : (fetch ()).run s = .ok (fetchResult b.encoding) s)
    (decodeA : a.encoding.decode.run s = .ok a.instr s)
    (decodeB : b.encoding.decode.run s = .ok b.instr s)
    (retireA : (retireDecoded a.encoding.width a.instr).run s = .ok true leftAfter)
    (retireB : (retireDecoded b.encoding.width b.instr).run s = .ok true rightAfter) :
    observe base a s = observe base b s ∧ leftAfter = rightAfter := by
  have enc := encoding_eq (EStateM.Result.ok.inj (fetchA.symm.trans fetchB)).1
  rw [enc] at decodeA
  have inst := (EStateM.Result.ok.inj (decodeA.symm.trans decodeB)).1
  rw [enc, inst] at retireA
  exact ⟨observations_match ma mb (Option.some.inj (pcA.symm.trans pcB)) enc inst,
    (EStateM.Result.ok.inj (retireA.symm.trans retireB)).2⟩

/-- Match arbitrary prefixes in the unfiltered Sail replay relation against the
constructed execution, including prefixes whose caller has not yet returned. -/
theorem FramedReplay.match_prefix {base returnAddress : Address} {s final other : Machine}
    {canonicalSites otherSites : List Observation}
    (outside : ∀ site ∈ sites, returnAddress ≠ base + BitVec.ofNat 64 site.offset)
    (run : FramedReplay base s canonicalSites final) (returns : final.regs.get? .PC = some returnAddress)
    (execution : Replay base s otherSites other) :
    otherSites.length ≤ canonicalSites.length ∧ Preserves s other ∧
      (other.regs.get? .PC = some returnAddress → canonicalSites = otherSites ∧ final = other) := by
  induction run generalizing other otherSites with
  | done s =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, Preserves.refl s, fun _ => ⟨rfl, rfl⟩⟩
    | next site member atPC =>
      exact False.elim (outside site member (Option.some.inj (returns.symm.trans atPC)))
  | @next s after final event tail first frame rest ih =>
    cases first with
    | next site member atPC fetched decoded retired unit =>
      cases unit
      cases execution with
      | done =>
        refine ⟨Nat.zero_le _, Preserves.refl s, fun returned => ?_⟩
        exact False.elim (outside site member (Option.some.inj (returned.symm.trans atPC)))
      | next alternative alternativeMember otherPC otherFetch otherDecode otherRetire otherRest =>
        obtain ⟨observation, state⟩ := retire_matches member alternativeMember atPC otherPC
          fetched otherFetch decoded otherDecode retired otherRetire
        obtain ⟨bound, protectedState, completed⟩ := ih returns (state.symm ▸ otherRest)
        refine ⟨Nat.succ_le_succ bound, frame.trans protectedState, fun returned => ?_⟩
        obtain ⟨sameTrace, sameFinal⟩ := completed returned
        exact ⟨by rw [observation, sameTrace], sameFinal⟩

theorem callTrace_length (base a b : Address) (bits : Nat) :
    (callTrace base a b bits).length = 9 * (bits / 8) + 6 + if bits % 8 = 0 then 0 else 6 := by
  have loopLength (x y : Address) (k : Nat) (extra : Bool) :
      (loopTrace base x y extra k).length = 9 * k + 4 + if extra then 6 else 0 := by
    induction k generalizing x y with
    | zero => cases extra <;> rfl
    | succ k ih =>
      simp only [loopTrace, List.length_append, ih]
      change 9 + _ = _
      omega
  simp only [callTrace, List.length_cons, loopLength]
  by_cases whole : bits % 8 = 0 <;> simp [whole] <;> omega

theorem callTrace_reads (base a b : Address) (bits : Nat) :
    (callTrace base a b bits).filterMap Observation.data = (List.range (Reference.prefixBytes bits)).flatMap
      (fun i => [a + BitVec.ofNat 64 i, b + BitVec.ofNat 64 i]) := by
  have loopReads (x y : Address) (k : Nat) (extra : Bool) :
      (loopTrace base x y extra k).filterMap Observation.data =
        (List.range (k + if extra then 1 else 0)).flatMap
          (fun i => [x + BitVec.ofNat 64 i, y + BitVec.ofNat 64 i]) := by
    induction k generalizing x y with
    | zero => cases extra <;> simp [loopTrace, returnTrace, remainderTrace, observationAt]
    | succ k ih =>
      have counts : k + 1 + (if extra then 1 else 0) = (k + (if extra then 1 else 0)) + 1 := by omega
      rw [loopTrace, List.filterMap_append, ih, counts, List.range_succ_eq_map]
      simp [roundTrace, observationAt, List.flatMap_map, address_offset, Nat.add_comm 1]
  change (loopTrace base a b (bits % 8 != 0) (bits / 8)).filterMap Observation.data = _
  by_cases whole : bits % 8 = 0 <;> simpa [Reference.prefixBytes, whole] using
    loopReads a b (bits / 8) (bits % 8 != 0)

end Discv5.Model.PrefixEqual.RISCV64
