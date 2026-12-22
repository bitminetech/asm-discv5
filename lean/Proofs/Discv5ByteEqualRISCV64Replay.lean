import Proofs.Discv5ByteEqualRISCV64Fetch
import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5ByteEqual

namespace Discv5.Model.ByteEqual.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem site_member (index : Fin 12) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

private def sequentialTarget (base : Address) (index : Fin 12) : Address :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

private def prepared (base : Address) (index : Fin 12) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

private theorem prepared_preserves (base : Address) (index : Fin 12) (s : Machine) :
    Preserves s (prepared base index s) :=
  update_preserves s .nextPC _ rfl

private theorem fetched_step {mapping : LinuxMapping} {initial before written : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 12) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [observe base (siteAt index) before] (put written .PC target) := by
  obtain ⟨compressed, landingPads⟩ := env.platform.profile before beforeProtected
  refine .next (siteAt index) (site_member index) atPC
    (fetch_site env.platform env.image env.valid env.even beforeProtected (site_member index) atPC)
    (decoded_with_extensions before compressed landingPads (site_member index)) ?_ (.done _)
  exact retire_site (site_member index) _ _ atPC handler next

private def advanced (base : Address) (index : Fin 12) (s : Machine) : Machine :=
  put (prepared base index s) .PC (sequentialTarget base index)

private def writeAdvanced (base : Address) (index : Fin 12) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

private def branchTo (base : Address) (index : Fin 12) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base index s) .nextPC target) .PC target

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : Replay base a x b) (next : Replay base b y c) :
    Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

private theorem put_present (s : Machine) (r : Register) (v : RegisterType r) (q : Register)
    (h : (s.regs.get? q).isSome = true) : ((put s r v).regs.get? q).isSome = true := by
  by_cases eq : q = r
  · subst q
    rw [read_put]
    rfl
  rw [read_put_other _ _ _ _ eq]
  exact h

/-- The proof records the frame of each actual fetched step separately. The
underlying machine relation itself contains no framing premise. -/
inductive FramedReplay (base : Address) : Machine → List Observation → Machine → Prop where
  | done (s : Machine) : FramedReplay base s [] s
  | next {s after final : Machine} {event : Observation} {tail : List Observation}
      (retired : Replay base s [event] after) (frame : Preserves s after)
      (present : ∀ r, (s.regs.get? r).isSome = true → (after.regs.get? r).isSome = true)
      (rest : FramedReplay base after tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : FramedReplay base a x b) (next : FramedReplay base b y c) :
    FramedReplay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next retired frame slots _ ih => exact .next retired frame slots (ih next)

theorem FramedReplay.present {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) :
    ∀ r, (s.regs.get? r).isSome = true → (final.regs.get? r).isSome = true := by
  induction run with
  | done => exact fun _ h => h
  | next _ _ slots _ ih => exact fun r h => ih r (slots r h)

theorem FramedReplay.raw {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) : Replay base s trace final := by
  induction run with
  | done => exact .done _
  | next retired _ _ _ ih => exact retired.trans ih

private theorem write_advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 12) (beforeProtected : Preserves initial before)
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
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ next) frame
    (fun q h => put_present _ .PC _ q (put_present _ register value q (put_present before .nextPC _ q h)))
    (.done _), frame⟩

private theorem advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 12) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (prepared base index before)) :
    let after := advanced base index before
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans (update_preserves _ .PC (sequentialTarget base index) rfl)
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put before .nextPC _))
    frame (fun q h => put_present _ .PC _ q (put_present before .nextPC _ q h)) (.done _), frame⟩

private theorem branch_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 12) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (target : Address)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) .nextPC target)) :
    let after := branchTo base index before target
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans
    ((update_preserves _ .nextPC target rfl).trans (update_preserves _ .PC target rfl))
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put _ .nextPC target))
    frame (fun q h => put_present _ .PC _ q (put_present _ .nextPC target q (put_present before .nextPC _ q h)))
    (.done _), frame⟩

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

private theorem sequential_pc (base : Address) (source destination : Fin 12)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    sequentialTarget base source = sitePC base destination := by
  rw [sequentialTarget, sitePC, sitePC, address_offset, adjacent]

private theorem written_pc (base : Address) (source destination : Fin 12) (s : Machine) (reg : Register)
    (value : RegisterType reg)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (writeAdvanced base source s reg value).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem advanced_pc (base : Address) (source destination : Fin 12) (s : Machine)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (advanced base source s).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem exit_address (base : Address) :
    sitePC base 1 + 26#64 = sitePC base 10 := by
  change base + 2#64 + 26#64 = base + 28#64
  rw [BitVec.add_assoc]
  rfl

private theorem back_address (base : Address) :
    sitePC base 9 - 24#64 = sitePC base 1 := by
  change base + 26#64 - 24#64 = base + 2#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem round_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 1))
    (a b n acc : Address) (knownA : s.regs.get? .x10 = some a)
    (knownB : s.regs.get? .x11 = some b) (knownN : s.regs.get? .x12 = some n)
    (knownAcc : s.regs.get? .x6 = some acc) (nonempty : n ≠ 0#64)
    (grantA : leaseA.Contains a ∨ leaseB.Contains a) (grantB : leaseA.Contains b ∨ leaseB.Contains b) :
    ∃ final, FramedReplay base s (roundTrace base a b) final ∧ Preserves s final ∧
      final.regs.get? .PC = some (sitePC base 1) ∧
      final.regs.get? .x10 = some (a + 1#64) ∧ final.regs.get? .x11 = some (b + 1#64) ∧
      final.regs.get? .x12 = some (n - 1#64) ∧
      final.regs.get? .x6 = some (acc ||| ((mapping.byteAt a).zeroExtend 64 ^^^ (mapping.byteAt b).zeroExtend 64)) := by
  let ba := (mapping.byteAt a).zeroExtend 64
  let bb := (mapping.byteAt b).zeroExtend 64
  let checked := advanced base 1 s
  let readA := writeAdvanced base 2 checked .x5 ba
  let readB := writeAdvanced base 3 readA .x7 bb
  let differ := writeAdvanced base 4 readB .x5 (ba ^^^ bb)
  let merge := writeAdvanced base 5 differ .x6 (acc ||| (ba ^^^ bb))
  let incA := writeAdvanced base 6 merge .x10 (a + 1#64)
  let incB := writeAdvanced base 7 incA .x11 (b + 1#64)
  let dec := writeAdvanced base 8 incB .x12 (n - 1#64)
  let final := branchTo base 9 dec (sitePC base 1)
  have exitAligned : Sail.BitVec.access (sitePC base 1 + 26#64) 0 = 0#1 := by
    rw [exit_address]
    exact aligned_offset base env.even 28 (by decide)
  have headPrepared := same.trans (prepared_preserves base 1 s)
  have test := run_branch (prepared base 1 s) (sitePC base 1) n
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atHead)
    ((read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans knownN)
    exitAligned (env.platform.profile _ headPrepared).1
  rw [if_neg nonempty] at test
  obtain ⟨guardRun, guardFrame⟩ := advance_step env 1 same atHead test

  have checkedSame : Preserves initial checked := same.trans guardFrame
  have checkedA : checked.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [checked, advanced, prepared, read_put_other, knownA]
  have preparedA : (prepared base 2 checked).regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [prepared, read_put_other, checkedA]
  obtain ⟨leftRun, leftFrame⟩ := write_advance_step env 2 checkedSame (advanced_pc base 1 2 s (by decide))
    .x5 ba rfl (by decide) (run_load_left _ _
      (vmem_left env (checkedSame.trans (prepared_preserves base 2 checked)) a preparedA grantA))

  have readASame : Preserves initial readA := checkedSame.trans leftFrame
  have readAB : readA.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only
      [readA, writeAdvanced, checked, advanced, prepared, read_put_other, knownB]
  have preparedB : (prepared base 3 readA).regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [prepared, read_put_other, readAB]
  obtain ⟨rightRun, rightFrame⟩ := write_advance_step env 3 readASame
    (written_pc base 2 3 checked .x5 ba (by decide)) .x7 bb rfl (by decide)
    (run_load_right _ _
      (vmem_right env (readASame.trans (prepared_preserves base 3 readA)) b preparedB grantB))

  have readBSame : Preserves initial readB := readASame.trans rightFrame
  have leftByte : (prepared base 4 readB).regs.get? .x5 = some ba := by
    simp (config := {decide := true}) only [prepared, readB, readA, writeAdvanced, read_put_other, read_put]
  have rightByte : (prepared base 4 readB).regs.get? .x7 = some bb := by
    simp (config := {decide := true}) only [prepared, readB, writeAdvanced, read_put_other, read_put]
  obtain ⟨xorRun, xorFrame⟩ := write_advance_step env 4 readBSame
    (written_pc base 3 4 readA .x7 bb (by decide)) .x5 (ba ^^^ bb) rfl (by decide)
    (run_xor _ _ _ leftByte rightByte)

  have differSame : Preserves initial differ := readBSame.trans xorFrame
  have old : (prepared base 5 differ).regs.get? .x6 = some acc := by
    simp (config := {decide := true}) only
      [prepared, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownAcc]
  have xorValue : (prepared base 5 differ).regs.get? .x5 = some (ba ^^^ bb) := by
    simp (config := {decide := true}) only [prepared, differ, writeAdvanced, read_put_other, read_put]
  obtain ⟨orRun, orFrame⟩ := write_advance_step env 5 differSame
    (written_pc base 4 5 readB .x5 (ba ^^^ bb) (by decide)) .x6 (acc ||| (ba ^^^ bb)) rfl (by decide)
    (run_or _ _ _ old xorValue)

  have mergeSame : Preserves initial merge := differSame.trans orFrame
  have leftPointer : (prepared base 6 merge).regs.get? .x10 = some a := by
    simp (config := {decide := true}) only
      [prepared, merge, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownA]
  obtain ⟨incLeftRun, incLeftFrame⟩ := write_advance_step env 6 mergeSame
    (written_pc base 5 6 differ .x6 (acc ||| (ba ^^^ bb)) (by decide)) .x10 (a + 1#64) rfl (by decide)
    (run_inc_left _ _ leftPointer)

  have incASame : Preserves initial incA := mergeSame.trans incLeftFrame
  have rightPointer : (prepared base 7 incA).regs.get? .x11 = some b := by
    simp (config := {decide := true}) only
      [prepared, incA, merge, differ, readB, readA, checked, advanced, writeAdvanced, read_put_other, knownB]
  obtain ⟨incRightRun, incRightFrame⟩ := write_advance_step env 7 incASame
    (written_pc base 6 7 merge .x10 (a + 1#64) (by decide)) .x11 (b + 1#64) rfl (by decide)
    (run_inc_right _ _ rightPointer)

  have incBSame : Preserves initial incB := incASame.trans incRightFrame
  have oldCount : (prepared base 8 incB).regs.get? .x12 = some n := by
    simp (config := {decide := true}) only
      [prepared, incB, incA, merge, differ, readB, readA, checked, advanced, writeAdvanced,
        read_put_other, knownN]
  obtain ⟨decRun, decFrame⟩ := write_advance_step env 8 incBSame
    (written_pc base 7 8 incA .x11 (b + 1#64) (by decide)) .x12 (n - 1#64) rfl (by decide)
    (run_decrement _ _ oldCount)

  have decSame : Preserves initial dec := incBSame.trans decFrame
  have decPC : dec.regs.get? .PC = some (sitePC base 9) :=
    written_pc base 8 9 incB .x12 (n - 1#64) (by decide)
  have headAligned : Sail.BitVec.access (sitePC base 9 - 24#64) 0 = 0#1 := by
    rw [back_address]
    exact aligned_offset base env.even 2 (by decide)
  have jump := run_back (prepared base 9 dec) (sitePC base 9) (sequentialTarget base 9)
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans decPC)
    (read_put _ .nextPC _) headAligned
    (env.platform.profile _ (decSame.trans (prepared_preserves base 9 dec))).1
  rw [back_address] at jump
  obtain ⟨backRun, backFrame⟩ := branch_step env 9 decSame decPC (sitePC base 1) jump

  have assembled := guardRun.trans (leftRun.trans (rightRun.trans (xorRun.trans (orRun.trans
    (incLeftRun.trans (incRightRun.trans (decRun.trans backRun)))))))
  have leftAddress : left checked = a := by simp [left, checkedA]
  have rightAddress : right readA = b := by simp [right, readAB]
  change FramedReplay base s
    [observationAt base (siteAt 1) none, observationAt base (siteAt 2) (some (left checked)),
     observationAt base (siteAt 3) (some (right readA)), observationAt base (siteAt 4) none,
     observationAt base (siteAt 5) none, observationAt base (siteAt 6) none,
     observationAt base (siteAt 7) none, observationAt base (siteAt 8) none,
     observationAt base (siteAt 9) none] final at assembled
  rw [leftAddress, rightAddress] at assembled
  refine ⟨final, assembled, guardFrame.trans (leftFrame.trans (rightFrame.trans
    (xorFrame.trans (orFrame.trans (incLeftFrame.trans (incRightFrame.trans
      (decFrame.trans backFrame))))))), read_put _ .PC _, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only
      [final, branchTo, prepared, dec, incB, incA, merge, writeAdvanced, read_put_other, read_put]
    <;> rfl

private theorem return_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 1))
    (empty : s.regs.get? .x12 = some 0#64) (acc returnAddress : Address)
    (knownAcc : s.regs.get? .x6 = some acc) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (returnTrace base) final ∧ Preserves s final ∧
      final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (if acc = 0#64 then 1#64 else 0#64) := by
  let checked := branchTo base 1 s (sitePC base 10)
  let value : Address := if acc = 0#64 then 1#64 else 0#64
  let result := writeAdvanced base 10 checked .x10 value
  let final := branchTo base 11 result returnAddress
  have exitAligned : Sail.BitVec.access (sitePC base 1 + 26#64) 0 = 0#1 := by
    rw [exit_address]
    exact aligned_offset base env.even 28 (by decide)
  have test := run_branch (prepared base 1 s) (sitePC base 1) 0#64
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atHead)
    ((read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans empty)
    exitAligned (env.platform.profile _ (same.trans (prepared_preserves base 1 s))).1
  rw [exit_address] at test
  obtain ⟨guardRun, guardFrame⟩ := branch_step env 1 same atHead (sitePC base 10) test

  have checkedSame : Preserves initial checked := same.trans guardFrame
  have preparedAcc : (prepared base 10 checked).regs.get? .x6 = some acc := by
    simp (config := {decide := true}) only [prepared, checked, branchTo, read_put_other, knownAcc]
  obtain ⟨resultRun, resultFrame⟩ := write_advance_step env 10 checkedSame
    (read_put _ .PC (sitePC base 10)) .x10 value rfl (by decide) (run_result _ _ preparedAcc)

  have resultSame : Preserves initial result := checkedSame.trans resultFrame
  have ready := resultSame.trans (prepared_preserves base 11 result)
  have atLink : (prepared base 11 result).regs.get? .x1 = some returnAddress :=
    (ready.registers .x1 rfl).trans knownLink
  obtain ⟨compressed, landingPads⟩ := env.platform.profile _ ready
  have ret := run_return (prepared base 11 result) returnAddress (sequentialTarget base 11)
    atLink (read_put _ .nextPC _) returnEven compressed landingPads
  obtain ⟨returnRun, returnFrame⟩ := branch_step env 11 resultSame
    (written_pc base 10 11 checked .x10 value (by decide)) returnAddress ret
  refine ⟨final, guardRun.trans (resultRun.trans returnRun),
    guardFrame.trans (resultFrame.trans returnFrame), read_put _ .PC _, ?_⟩
  simp (config := {decide := true}) only [final, result, branchTo, writeAdvanced, prepared, read_put_other, read_put]
  rfl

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

private noncomputable def loopResult (mapping : LinuxMapping) (a b : Address) (n : Nat)
    (acc : Address) : Address :=
  @ite _ (acc = 0#64 ∧ sameBytes mapping a b n) (Classical.propDecidable _) 1#64 0#64

private theorem loop_replay {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (count : Nat) (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 1))
    (a b n acc : Address) (knownA : s.regs.get? .x10 = some a) (knownB : s.regs.get? .x11 = some b)
    (knownN : s.regs.get? .x12 = some n) (knownAcc : s.regs.get? .x6 = some acc)
    (nNat : n.toNat = count) (readable : readableTail a b count leaseA leaseB)
    (returnAddress : Address) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (loopTrace base a b count) final ∧ Preserves s final ∧
      final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (loopResult mapping a b count acc) := by
  induction count generalizing s a b n acc with
  | zero =>
    have isZero : n = 0#64 := BitVec.eq_of_toNat_eq nNat
    rw [isZero] at knownN
    obtain ⟨final, run, frame, returned, result⟩ :=
      return_replay env same atHead knownN acc returnAddress knownAcc knownLink returnEven
    exact ⟨final, run, frame, returned, by simpa [loopResult, sameBytes] using result⟩
  | succ k ih =>
    have nonempty : n ≠ 0#64 := by
      intro equality
      rw [equality] at nNat
      exact Nat.succ_ne_zero k nNat.symm
    obtain ⟨allowedLeft, allowedRight⟩ := readable 0 (by omega)
    have leftGrant : leaseA.Contains a ∨ leaseB.Contains a := by simpa using allowedLeft
    have rightGrant : leaseA.Contains b ∨ leaseB.Contains b := by simpa using allowedRight
    obtain ⟨next, round, headFrame, atNext, nextA, nextB, nextN, nextAcc⟩ :=
      round_replay env same atHead a b n acc knownA knownB knownN knownAcc nonempty leftGrant rightGrant
    have decreased : (n - 1#64).toNat = k := by
      rw [BitVec.toNat_sub_of_le]
      · simp [nNat]
      · simp [BitVec.le_def, nNat]
    have readableRest : readableTail (a + 1#64) (b + 1#64) k leaseA leaseB := by
      intro i inside
      change (_ ∨ _) ∧ (_ ∨ _)
      have old := readable (i + 1) (by omega)
      change
        (leaseA.Contains (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ∨
          leaseB.Contains (a + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) ∧
        (leaseA.Contains (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ∨
          leaseB.Contains (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
      simpa only [address_offset, Nat.add_comm 1 i] using old
    obtain ⟨final, tail, tailFrame, returned, result⟩ :=
      ih (same.trans headFrame) atNext _ _ _ _ nextA nextB nextN nextAcc decreased readableRest
    refine ⟨final, round.trans tail, headFrame.trans tailFrame, returned, ?_⟩
    let nextAccValue := acc ||| ((mapping.byteAt a).zeroExtend 64 ^^^ (mapping.byteAt b).zeroExtend 64)
    have zeroIff : nextAccValue = 0#64 ↔ acc = 0#64 ∧ mapping.byteAt a = mapping.byteAt b := by
      unfold nextAccValue
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, extend_eq]
    have test :
        (nextAccValue = 0#64 ∧ sameBytes mapping (a + 1#64) (b + 1#64) k) ↔
          (acc = 0#64 ∧ sameBytes mapping a b (k + 1)) := by
      rw [zeroIff, moreBytes, and_assoc]
    have valueEq : loopResult mapping (a + 1#64) (b + 1#64) k nextAccValue =
        loopResult mapping a b (k + 1) acc := by
      unfold loopResult
      by_cases equal : acc = 0#64 ∧ sameBytes mapping a b (k + 1)
      · rw [if_pos equal, if_pos (test.mpr equal)]
      · rw [if_neg equal, if_neg (fun yes => equal (test.mp yes))]
    exact result.trans (congrArg some valueEq)

/-- Fetched whole-call replay and reference result under the Linux U-mode
ordinary-RAM boundary. The two input ranges remain caller-owned leases. -/
theorem replay_call {mapping : LinuxMapping} {initial : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (entryPC : initial.regs.get? .PC = some base)
    (a b n returnAddress : Address) (knownA : initial.regs.get? .x10 = some a)
    (knownB : initial.regs.get? .x11 = some b) (knownN : initial.regs.get? .x12 = some n)
    (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1)
    (readable : readableTail a b n.toNat leaseA leaseB) :
    ∃ final, FramedReplay base initial (callTrace base a b n.toNat) final ∧
      Preserves initial final ∧ final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (Reference.byteEqual
        (fun i => mapping.byteAt (a + BitVec.ofNat 64 i))
        (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) n.toNat) := by
  let start := writeAdvanced base 0 initial .x6 0#64
  have atEntry : initial.regs.get? .PC = some (sitePC base 0) := by
    change initial.regs.get? .PC = some (base + 0#64)
    simpa using entryPC
  obtain ⟨setupRun, setupFrame⟩ := write_advance_step env 0 (Preserves.refl initial) atEntry
    .x6 0#64 rfl (by decide) (run_clear _)
  have startA : start.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, knownA]
  have startB : start.regs.get? .x11 = some b := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, knownB]
  have startN : start.regs.get? .x12 = some n := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, knownN]
  have startAcc : start.regs.get? .x6 = some 0#64 := by
    simp (config := {decide := true}) only [start, writeAdvanced, read_put_other, read_put]
  obtain ⟨final, tail, frame, returned, result⟩ := loop_replay env n.toNat setupFrame
    (written_pc base 0 1 initial .x6 0#64 (by decide)) a b n 0#64 startA startB startN startAcc
    rfl readable returnAddress knownLink returnEven
  refine ⟨final, setupRun.trans tail, setupFrame.trans frame, returned, ?_⟩
  simpa [loopResult, Reference.byteEqual, sameBytes, List.all_eq_true, List.mem_range] using result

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
  | @next s after final event tail first frame _ rest ih =>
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

theorem callTrace_length (base a b : Address) (n : Nat) :
    (callTrace base a b n).length = 9 * n + 4 := by
  have loopLength (x y : Address) (k : Nat) : (loopTrace base x y k).length = 9 * k + 3 := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simp [loopTrace, roundTrace, ih] <;> omega
  simp [callTrace, loopLength]

theorem callTrace_reads (base a b : Address) (n : Nat) :
    (callTrace base a b n).filterMap Observation.data = (List.range n).flatMap
      (fun i => [a + BitVec.ofNat 64 i, b + BitVec.ofNat 64 i]) := by
  have loopReads (x y : Address) (k : Nat) :
      (loopTrace base x y k).filterMap Observation.data = (List.range k).flatMap
        (fun i => [x + BitVec.ofNat 64 i, y + BitVec.ofNat 64 i]) := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih =>
      rw [loopTrace, List.filterMap_append, ih, List.range_succ_eq_map]
      simp [roundTrace, observationAt, List.flatMap_map, address_offset, Nat.add_comm 1]
  exact loopReads a b n

end Discv5.Model.ByteEqual.RISCV64
