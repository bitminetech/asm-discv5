import Proofs.Discv5CloserRISCV64Fetch
import Proofs.Discv5CloserRISCV64Execute
import Proofs.RISCV64LinuxRAMData
import Reference.Discv5Closer
import Proofs.Discv5CloserEthLib

namespace Discv5.Model.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem site_member (index : Fin 17) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

private def sequentialTarget (base : Address) (index : Fin 17) : Address :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

private def prepared (base : Address) (index : Fin 17) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

private theorem prepared_preserves (base : Address) (index : Fin 17) (s : Machine) :
    Preserves s (prepared base index s) :=
  update_preserves s .nextPC _ rfl

private theorem fetched_step {mapping : LinuxMapping} {initial before written : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (index : Fin 17) (beforeProtected : Preserves initial before)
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

private def advanced (base : Address) (index : Fin 17) (s : Machine) : Machine :=
  put (prepared base index s) .PC (sequentialTarget base index)

private def writeAdvanced (base : Address) (index : Fin 17) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

private def branchTo (base : Address) (index : Fin 17) (s : Machine) (target : Address) : Machine :=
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

theorem FramedReplay.kept {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) : Preserves s final := by
  induction run with
  | done => exact Preserves.refl _
  | next _ frame _ ih => exact frame.trans ih

private theorem write_advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (index : Fin 17) (beforeProtected : Preserves initial before)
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
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (index : Fin 17) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (prepared base index before)) :
    let after := advanced base index before
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans (update_preserves _ .PC (sequentialTarget base index) rfl)
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put before .nextPC _))
    frame (.done _), frame⟩

private theorem branch_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (index : Fin 17) (beforeProtected : Preserves initial before)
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
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (address : Address)
    (permitted : authorized leaseA leaseB leaseT address) :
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
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (register : regidx) (address : Address)
    (reads : (rX_bits register).run s = .ok address s)
    (permitted : authorized leaseA leaseB leaseT address) :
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

private theorem sequential_pc (base : Address) (source destination : Fin 17)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    sequentialTarget base source = sitePC base destination := by
  rw [sequentialTarget, sitePC, sitePC, address_offset, adjacent]

private theorem written_pc (base : Address) (source destination : Fin 17) (s : Machine) (reg : Register)
    (value : RegisterType reg)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (writeAdvanced base source s reg value).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem advanced_pc (base : Address) (source destination : Fin 17) (s : Machine)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    (advanced base source s).regs.get? .PC = some (sitePC base destination) := by
  rw [← sequential_pc base source destination adjacent]
  exact read_put _ .PC _

private theorem extend_eq (a b : BitVec 8) :
    a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro equal
    have truncated := congrArg (BitVec.setWidth 8) equal
    simpa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8))] using truncated
  · exact congrArg (BitVec.zeroExtend 64)

structure Scanned (s final : Machine) (base a b target : Address) (i : Nat) (mapping : LinuxMapping) : Prop where
  pc : final.regs.get? .PC = some (if mapping.byteAt (a + BitVec.ofNat 64 i) =
    mapping.byteAt (b + BitVec.ofNat 64 i) then sitePC base 10 else sitePC base 15)
  left : final.regs.get? .x10 = some a
  right : final.regs.get? .x11 = some b
  targetReg : final.regs.get? .x12 = some target
  index : final.regs.get? .x5 = some (BitVec.ofNat 64 i)
  maskedA : final.regs.get? .x6 = some ((mapping.byteAt (a + BitVec.ofNat 64 i)).zeroExtend 64 ^^^
    (mapping.byteAt (target + BitVec.ofNat 64 i)).zeroExtend 64)
  maskedB : final.regs.get? .x7 = some ((mapping.byteAt (b + BitVec.ofNat 64 i)).zeroExtend 64 ^^^
    (mapping.byteAt (target + BitVec.ofNat 64 i)).zeroExtend 64)

set_option linter.unusedSimpArgs false in
private theorem scan_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 1))
    (a b target : Address) (i : Nat)
    (knownA : s.regs.get? .x10 = some a) (knownB : s.regs.get? .x11 = some b)
    (knownTarget : s.regs.get? .x12 = some target) (knownI : s.regs.get? .x5 = some (BitVec.ofNat 64 i))
    (grantA : authorized leaseA leaseB leaseT (a + BitVec.ofNat 64 i))
    (grantB : authorized leaseA leaseB leaseT (b + BitVec.ofNat 64 i))
    (grantT : authorized leaseA leaseB leaseT (target + BitVec.ofNat 64 i)) :
    ∃ final, FramedReplay base s (scanTrace base a b target i) final ∧
      Preserves s final ∧ Scanned s final base a b target i mapping := by
  let addressA := a + BitVec.ofNat 64 i
  let addressB := b + BitVec.ofNat 64 i
  let addressT := target + BitVec.ofNat 64 i
  let byteA := (mapping.byteAt addressA).zeroExtend 64
  let byteB := (mapping.byteAt addressB).zeroExtend 64
  let byteT := (mapping.byteAt addressT).zeroExtend 64
  let maskedA := byteA ^^^ byteT
  let maskedB := byteB ^^^ byteT
  let s1 := writeAdvanced base 1 s .x6 addressA
  let s2 := writeAdvanced base 2 s1 .x6 byteA
  let s3 := writeAdvanced base 3 s2 .x7 addressB
  let s4 := writeAdvanced base 4 s3 .x7 byteB
  let s5 := writeAdvanced base 5 s4 .x28 addressT
  let s6 := writeAdvanced base 6 s5 .x28 byteT
  let s7 := writeAdvanced base 7 s6 .x6 maskedA
  let s8 := writeAdvanced base 8 s7 .x7 maskedB
  have base1 : (prepared base 1 s).regs.get? .x10 = some (a) := by
    simp (config := {decide := true}) only [prepared, writeAdvanced, read_put_other, read_put, knownA]
  have index1 : (prepared base 1 s).regs.get? .x5 = some (BitVec.ofNat 64 i) := by
    simp (config := {decide := true}) only [prepared, writeAdvanced, read_put_other, read_put, knownI]
  obtain ⟨run1, frame1⟩ := write_advance_step env 1 same atHead
    .x6 addressA rfl (by decide) (run_address_a _ _ _ base1 index1)
  have same1 := same.trans frame1
  have pointer2 : (prepared base 2 s1).regs.get? .x6 = some (addressA) := by
    simp (config := {decide := true}) only [prepared, s1, writeAdvanced, read_put_other, read_put]
  have src2 : (rX_bits (r 6)).run (prepared base 2 s1) =
      .ok addressA (prepared base 2 s1) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x6 addressA pointer2]
  have vmem2 := vmem_from_register env (same1.trans (prepared_preserves base 2 s1))
    (r 6) addressA src2 grantA
  obtain ⟨run2, frame2⟩ := write_advance_step env 2 same1 (written_pc base 1 2 s .x6 addressA (by decide))
    .x6 byteA rfl (by decide) (run_load_a _ _ vmem2)
  have same2 := same1.trans frame2
  have base3 : (prepared base 3 s2).regs.get? .x11 = some (b) := by
    simp (config := {decide := true}) only [prepared, s2, s1, writeAdvanced, read_put_other, read_put, knownB]
  have index3 : (prepared base 3 s2).regs.get? .x5 = some (BitVec.ofNat 64 i) := by
    simp (config := {decide := true}) only [prepared, s2, s1, writeAdvanced, read_put_other, read_put, knownI]
  obtain ⟨run3, frame3⟩ := write_advance_step env 3 same2 (written_pc base 2 3 s1 .x6 byteA (by decide))
    .x7 addressB rfl (by decide) (run_address_b _ _ _ base3 index3)
  have same3 := same2.trans frame3
  have pointer4 : (prepared base 4 s3).regs.get? .x7 = some (addressB) := by
    simp (config := {decide := true}) only [prepared, s3, writeAdvanced, read_put_other, read_put]
  have src4 : (rX_bits (r 7)).run (prepared base 4 s3) =
      .ok addressB (prepared base 4 s3) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x7 addressB pointer4]
  have vmem4 := vmem_from_register env (same3.trans (prepared_preserves base 4 s3))
    (r 7) addressB src4 grantB
  obtain ⟨run4, frame4⟩ := write_advance_step env 4 same3 (written_pc base 3 4 s2 .x7 addressB (by decide))
    .x7 byteB rfl (by decide) (run_load_b _ _ vmem4)
  have same4 := same3.trans frame4
  have base5 : (prepared base 5 s4).regs.get? .x12 = some (target) := by
    simp (config := {decide := true}) only [prepared, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put, knownTarget]
  have index5 : (prepared base 5 s4).regs.get? .x5 = some (BitVec.ofNat 64 i) := by
    simp (config := {decide := true}) only [prepared, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put, knownI]
  obtain ⟨run5, frame5⟩ := write_advance_step env 5 same4 (written_pc base 4 5 s3 .x7 byteB (by decide))
    .x28 addressT rfl (by decide) (run_address_target _ _ _ base5 index5)
  have same5 := same4.trans frame5
  have pointer6 : (prepared base 6 s5).regs.get? .x28 = some (addressT) := by
    simp (config := {decide := true}) only [prepared, s5, writeAdvanced, read_put_other, read_put]
  have src6 : (rX_bits (r 28)).run (prepared base 6 s5) =
      .ok addressT (prepared base 6 s5) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x28 addressT pointer6]
  have vmem6 := vmem_from_register env (same5.trans (prepared_preserves base 6 s5))
    (r 28) addressT src6 grantT
  obtain ⟨run6, frame6⟩ := write_advance_step env 6 same5 (written_pc base 5 6 s4 .x28 addressT (by decide))
    .x28 byteT rfl (by decide) (run_load_target _ _ vmem6)
  have same6 := same5.trans frame6
  have value7 : (prepared base 7 s6).regs.get? .x6 = some (byteA) := by
    simp (config := {decide := true}) only [prepared, s6, s5, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put]
  have key7 : (prepared base 7 s6).regs.get? .x28 = some (byteT) := by
    simp (config := {decide := true}) only [prepared, s6, s5, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put]
  obtain ⟨run7, frame7⟩ := write_advance_step env 7 same6 (written_pc base 6 7 s5 .x28 byteT (by decide))
    .x6 maskedA rfl (by decide) (run_mask_a _ _ _ value7 key7)
  have same7 := same6.trans frame7
  have value8 : (prepared base 8 s7).regs.get? .x7 = some (byteB) := by
    simp (config := {decide := true}) only [prepared, s7, s6, s5, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put]
  have key8 : (prepared base 8 s7).regs.get? .x28 = some (byteT) := by
    simp (config := {decide := true}) only [prepared, s7, s6, s5, s4, s3, s2, s1, writeAdvanced, read_put_other, read_put]
  obtain ⟨run8, frame8⟩ := write_advance_step env 8 same7 (written_pc base 7 8 s6 .x6 maskedA (by decide))
    .x7 maskedB rfl (by decide) (run_mask_b _ _ _ value8 key8)
  have same8 := same7.trans frame8
  have beforeBranch : s8.regs.get? .PC = some (sitePC base 9) :=
    written_pc base 8 9 s7 .x7 maskedB (by decide)
  have targetEq : sitePC base 9 + 18#64 = sitePC base 15 := by
    change base + 34#64 + 18#64 = base + 52#64
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 9 + 18#64) 0 = 0#1 := by
    rw [targetEq]
    exact aligned_offset base env.even 52 (by decide)
  have lastA : (prepared base 9 s8).regs.get? .x6 = some maskedA := by
    simp (config := {decide := true}) only [prepared, s8, s7, writeAdvanced, read_put_other, read_put]
  have lastB : (prepared base 9 s8).regs.get? .x7 = some maskedB := by
    simp (config := {decide := true}) only [prepared, s8, writeAdvanced, read_put_other, read_put]
  have flags := run_diff_jump (prepared base 9 s8) (sitePC base 9) maskedA maskedB
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans beforeBranch)
    lastA lastB aligned (env.platform.profile _ (same8.trans (prepared_preserves base 9 s8))).1
  rw [targetEq] at flags
  have equalIff : maskedA = maskedB ↔ mapping.byteAt addressA = mapping.byteAt addressB := by
    change byteA ^^^ byteT = byteB ^^^ byteT ↔ _
    exact (Reference.Closer.xor_right_inj _ _ _).trans (extend_eq _ _)
  have first := run1.trans (run2.trans (run3.trans (run4.trans (run5.trans (run6.trans
    (run7.trans run8))))))
  change FramedReplay base s
    [observationAt base (siteAt 1) none, observationAt base (siteAt 2) (s1.regs.get? .x6),
     observationAt base (siteAt 3) none, observationAt base (siteAt 4) (s3.regs.get? .x7),
     observationAt base (siteAt 5) none, observationAt base (siteAt 6) (s5.regs.get? .x28),
     observationAt base (siteAt 7) none, observationAt base (siteAt 8) none] s8 at first
  have addrA : s1.regs.get? .x6 = some addressA := by
    simp (config := {decide := true}) only [s1, writeAdvanced, read_put, read_put_other]
  have addrB : s3.regs.get? .x7 = some addressB := by
    simp (config := {decide := true}) only [s3, writeAdvanced, read_put, read_put_other]
  have addrT : s5.regs.get? .x28 = some addressT := by
    simp (config := {decide := true}) only [s5, writeAdvanced, read_put, read_put_other]
  rw [addrA, addrB, addrT] at first
  have toScan : Preserves s s8 := first.kept
  by_cases equal : mapping.byteAt addressA = mapping.byteAt addressB
  · rw [if_pos (equalIff.mpr equal)] at flags
    obtain ⟨branch, frame⟩ := advance_step env 9 same8 beforeBranch flags
    refine ⟨_, first.trans branch, toScan.trans frame, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [addressA, addressB, equal] using (advanced_pc base 9 10 s8 (by decide))
    all_goals
      simp (config := {decide := true}) only [advanced, prepared, s8, s7, s6, s5, s4, s3, s2, s1,
        writeAdvanced, read_put_other, read_put, knownA, knownB, knownTarget, knownI] <;> rfl
  · rw [if_neg (fun eq => equal (equalIff.mp eq))] at flags
    obtain ⟨branch, frame⟩ := branch_step env 9 same8 beforeBranch (sitePC base 15) flags
    refine ⟨_, first.trans branch, toScan.trans frame, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [addressA, addressB, equal] using (read_put (put (prepared base 9 s8) .nextPC (sitePC base 15)) .PC (sitePC base 15))
    all_goals
      simp (config := {decide := true}) only [branchTo, prepared, s8, s7, s6, s5, s4, s3, s2, s1,
        writeAdvanced, read_put_other, read_put, knownA, knownB, knownTarget, knownI] <;> rfl

private theorem advance_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (atHead : s.regs.get? .PC = some (sitePC base 10))
    (i : Nat) (within : i < 32) (known : s.regs.get? .x5 = some (BitVec.ofNat 64 i)) :
    ∃ next, FramedReplay base s (advanceTrace base) next ∧ Preserves s next ∧
      next.regs.get? .x5 = some (BitVec.ofNat 64 (i + 1)) ∧
      next.regs.get? .x10 = s.regs.get? .x10 ∧
      next.regs.get? .PC = some (if i + 1 < 32 then sitePC base 1 else sitePC base 13) := by
  let nextIndex := BitVec.ofNat 64 (i + 1)
  let a := writeAdvanced base 10 s .x5 nextIndex
  let b := writeAdvanced base 11 a .x28 32#64
  have knownI : (prepared base 10 s).regs.get? .x5 = some (BitVec.ofNat 64 i) := by
    simp (config := {decide := true}) only [prepared, read_put_other, known]
  have increment : (execute_ITYPE 1 (r 5) (r 5) .ADDI).run (prepared base 10 s) =
      .ok (.Retire_Success ()) (put (prepared base 10 s) .x5 nextIndex) := by
    unfold nextIndex
    rw [BitVec.ofNat_add]
    exact run_inc _ _ knownI
  obtain ⟨inc, fa⟩ := write_advance_step env 10 same atHead .x5 nextIndex rfl (by decide) increment
  obtain ⟨setLimit, fb⟩ := write_advance_step env 11 (same.trans fa)
    (written_pc base 10 11 s .x5 nextIndex (by decide)) .x28 32#64 rfl (by decide)
    (run_set_limit _)
  have bPC : b.regs.get? .PC = some (sitePC base 12) := written_pc base 11 12 a .x28 32#64 (by decide)
  have indexKnown : (prepared base 12 b).regs.get? .x5 = some nextIndex := by
    simp (config := {decide := true}) only [prepared, b, a, writeAdvanced, read_put, read_put_other]
  have limit : (prepared base 12 b).regs.get? .x28 = some 32#64 := by
    simp (config := {decide := true}) only [prepared, b, writeAdvanced, read_put, read_put_other]
  have back : sitePC base 12 - 42#64 = sitePC base 1 := by
    change base + 44#64 - 42#64 = base + 2#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 12 - 42#64) 0 = 0#1 := by
    rw [back]
    exact aligned_offset base env.even 2 (by decide)
  have nextNat : nextIndex.toNat = i + 1 := by
    change (BitVec.ofNat 64 (i + 1)).toNat = i + 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have kept := fa.trans fb
  have beforeBranch := same.trans kept
  have decideNext := run_loop_jump (prepared base 12 b) (sitePC base 12) nextIndex
    ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans bPC) indexKnown limit aligned
    (env.platform.profile _ (beforeBranch.trans (prepared_preserves base 12 b))).1
  rw [back, nextNat] at decideNext
  by_cases more : i + 1 < 32
  · rw [if_pos more] at decideNext
    obtain ⟨branch, frame⟩ := branch_step env 12 beforeBranch bPC (sitePC base 1) decideNext
    refine ⟨_, inc.trans (setLimit.trans branch), kept.trans frame, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [branchTo, prepared, writeAdvanced, read_put, read_put_other] <;> rfl
    · simp (config := {decide := true}) only [branchTo, prepared, writeAdvanced, read_put_other]
    · rw [if_pos more]
      exact read_put _ .PC _
  · rw [if_neg more] at decideNext
    obtain ⟨branch, frame⟩ := advance_step env 12 beforeBranch bPC decideNext
    refine ⟨_, inc.trans (setLimit.trans branch), kept.trans frame, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [advanced, prepared, writeAdvanced, read_put, read_put_other] <;> rfl
    · simp (config := {decide := true}) only [advanced, prepared, writeAdvanced, read_put_other]
    · rw [if_neg more]
      exact advanced_pc base 12 13 b (by decide)

private theorem finish_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    {first last : Fin 17} {value : Address}
    (same : Preserves initial s) (atFinish : s.regs.get? .PC = some (sitePC base first))
    (returnAddress : Address) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1)
    (step : (executeScalar (siteAt first).scalar).run (prepared base first s) =
      .ok (.Retire_Success ()) (put (prepared base first s) .x10 value))
    (noData : observe base (siteAt first) s = observationAt base (siteAt first) none)
    (nextSite : (siteAt first).offset + (siteAt first).encoding.width = (siteAt last).offset)
    (retInstr : (siteAt last).scalar = .JALR (0, r 1, r 0)) :
    ∃ final,
      FramedReplay base s [observationAt base (siteAt first) none, observationAt base (siteAt last) none] final ∧
      Preserves s final ∧ final.regs.get? .PC = some returnAddress ∧ final.regs.get? .x10 = some value := by
  let after := writeAdvanced base first s .x10 value
  obtain ⟨result, frame⟩ := write_advance_step env first same atFinish .x10 value rfl (by decide) step
  rw [noData] at result
  have afterFrame := same.trans frame
  have preparedFrame := afterFrame.trans (prepared_preserves base last after)
  have atLink : (prepared base last after).regs.get? .x1 = some returnAddress :=
    (preparedFrame.registers .x1 rfl).trans knownLink
  obtain ⟨compressed, landingPads⟩ := env.platform.profile _ preparedFrame
  have handler : (executeScalar (siteAt last).scalar).run (prepared base last after) =
      .ok (.Retire_Success ()) (put (prepared base last after) .nextPC returnAddress) := by
    rw [retInstr]
    exact run_return _ returnAddress (sequentialTarget base last) atLink
      (read_put _ .nextPC _) returnEven compressed landingPads
  obtain ⟨finish, returnFrame⟩ := branch_step env last afterFrame
    (written_pc base first last s .x10 value nextSite) returnAddress handler
  have noReturnRead : observe base (siteAt last) after = observationAt base (siteAt last) none := by
    simp [observe, retInstr]
  rw [noReturnRead] at finish
  refine ⟨_, result.trans finish, frame.trans returnFrame, read_put _ .PC _, ?_⟩
  simp (config := {decide := true}) only [branchTo, prepared, writeAdvanced, read_put, read_put_other]

private theorem equal_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (atFinish : s.regs.get? .PC = some (sitePC base 13))
    (returnAddress : Address) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (equalTrace base) final ∧
      Preserves s final ∧ final.regs.get? .PC = some returnAddress ∧ final.regs.get? .x10 = some 0#64 :=
  finish_run (first := 13) (last := 14) env same atFinish returnAddress knownLink returnEven
    (run_equal _) rfl (by decide) rfl

private theorem unequal_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (same : Preserves initial s) (atFinish : s.regs.get? .PC = some (sitePC base 15))
    (a b returnAddress : Address) (knownA : s.regs.get? .x6 = some a)
    (knownB : s.regs.get? .x7 = some b) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (unequalTrace base) final ∧
      Preserves s final ∧ final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (if a.toNat < b.toNat then 1#64 else 0#64) := by
  have argA : (prepared base 15 s).regs.get? .x6 = some a := by
    simp (config := {decide := true}) only [prepared, read_put_other, knownA]
  have argB : (prepared base 15 s).regs.get? .x7 = some b := by
    simp (config := {decide := true}) only [prepared, read_put_other, knownB]
  exact finish_run (first := 15) (last := 16) env same atFinish returnAddress knownLink returnEven
    (run_order _ _ _ argA argB) rfl (by decide) rfl

private theorem zero_extend_unsigned (a b target : BitVec 8) :
    ((a.zeroExtend 64) ^^^ (target.zeroExtend 64)).toNat <
      ((b.zeroExtend 64) ^^^ (target.zeroExtend 64)).toNat ↔
      (a ^^^ target).ult (b ^^^ target) = true := by
  simp only [BitVec.zeroExtend_eq_setWidth, ← BitVec.setWidth_xor,
    BitVec.toNat_setWidth, BitVec.ult, decide_eq_true_eq]
  have left := (a ^^^ target).isLt
  have right := (b ^^^ target).isLt
  rw [Nat.mod_eq_of_lt (by omega : (a ^^^ target).toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : (b ^^^ target).toNat < 2^64)]

private theorem loop_run {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (a b target : Address) (i count : Nat) (remaining : i + count = 32)
    (same : Preserves initial s)
    (atHead : s.regs.get? .PC = some (if count = 0 then sitePC base 13 else sitePC base 1))
    (knownA : s.regs.get? .x10 = some a) (knownB : s.regs.get? .x11 = some b)
    (knownTarget : s.regs.get? .x12 = some target) (knownI : s.regs.get? .x5 = some (BitVec.ofNat 64 i))
    (grants : ∀ j < 32, authorized leaseA leaseB leaseT (a + BitVec.ofNat 64 j) ∧
      authorized leaseA leaseB leaseT (b + BitVec.ofNat 64 j) ∧
      authorized leaseA leaseB leaseT (target + BitVec.ofNat 64 j))
    (returnAddress : Address) (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1) :
    ∃ final, FramedReplay base s (loopTrace base a b target
      (fun j => mapping.byteAt (a + BitVec.ofNat 64 j)) (fun j => mapping.byteAt (b + BitVec.ofNat 64 j)) i count) final ∧
      Preserves s final ∧ final.regs.get? .PC = some returnAddress ∧ final.regs.get? .x10 = some
        (Reference.Closer.scan (fun j => mapping.byteAt (a + BitVec.ofNat 64 j))
          (fun j => mapping.byteAt (b + BitVec.ofNat 64 j))
          (fun j => mapping.byteAt (target + BitVec.ofNat 64 j)) i count) := by
  induction count generalizing s i with
  | zero => exact equal_run env same (by simpa using atHead) returnAddress knownLink returnEven
  | succ n ih =>
    have inside : i < 32 := by omega
    obtain ⟨grantA, grantB, grantT⟩ := grants i inside
    obtain ⟨checked, scan, scanFrame, scanned⟩ := scan_run env same (by simpa using atHead)
      a b target i knownA knownB knownTarget knownI grantA grantB grantT
    let x := mapping.byteAt (a + BitVec.ofNat 64 i)
    let y := mapping.byteAt (b + BitVec.ofNat 64 i)
    let key := mapping.byteAt (target + BitVec.ofNat 64 i)
    by_cases equal : x = y
    · have ready : checked.regs.get? .PC = some (sitePC base 10) := by
        have scannedPC := scanned.pc
        change checked.regs.get? .PC = some (if x = y then _ else _) at scannedPC
        rwa [if_pos equal] at scannedPC
      obtain ⟨next, advance, frame, nextIndex, nextA, nextPC⟩ :=
        advance_run env (same.trans scanFrame) ready i inside scanned.index
      have nextHead : next.regs.get? .PC = some (if n = 0 then sitePC base 13 else sitePC base 1) := by
        rw [nextPC]
        by_cases last : n = 0
        · have outside : ¬ i + 1 < 32 := by omega
          simp [last, outside]
        · have more : i + 1 < 32 := by omega
          simp [last, more]
      obtain ⟨final, tail, kept, returned, value⟩ :=
        ih (i + 1) (by omega) (same.trans (scanFrame.trans frame)) nextHead
          (nextA.trans scanned.left) ((frame.registers .x11 rfl).trans scanned.right)
          ((frame.registers .x12 rfl).trans scanned.targetReg) nextIndex
      refine ⟨final, ?_, scanFrame.trans (frame.trans kept), returned, ?_⟩
      · simpa [loopTrace, x, y, equal] using scan.trans (advance.trans tail)
      · simpa [Reference.Closer.scan, x, y, equal] using value
    · have ready : checked.regs.get? .PC = some (sitePC base 15) := by
        have scannedPC := scanned.pc
        change checked.regs.get? .PC = some (if x = y then _ else _) at scannedPC
        rwa [if_neg equal] at scannedPC
      obtain ⟨final, ending, frame, returned, value⟩ := unequal_run env (same.trans scanFrame)
        ready (x.zeroExtend 64 ^^^ key.zeroExtend 64) (y.zeroExtend 64 ^^^ key.zeroExtend 64)
        returnAddress scanned.maskedA scanned.maskedB knownLink returnEven
      refine ⟨final, ?_, scanFrame.trans frame, returned, ?_⟩
      · simpa [loopTrace, x, y, equal] using scan.trans ending
      · rw [value, Reference.Closer.scan]
        change some (if (x.zeroExtend 64 ^^^ key.zeroExtend 64).toNat <
          (y.zeroExtend 64 ^^^ key.zeroExtend 64).toNat then 1#64 else 0#64) =
            some (if x = y then _ else if (x ^^^ key).ult (y ^^^ key) then 1 else 0)
        rw [if_neg equal]
        by_cases below : (x ^^^ key).ult (y ^^^ key) = true
        · rw [if_pos ((zero_extend_unsigned x y key).mpr below), if_pos below] <;> rfl
        · rw [if_neg (fun yes => below ((zero_extend_unsigned x y key).mp yes)), if_neg below] <;> rfl

theorem replay_call {mapping : LinuxMapping} {initial : Machine} {base : Address}
    {leaseA leaseB leaseT : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB leaseT)
    (entryPC : initial.regs.get? .PC = some base)
    (a b target returnAddress : Address) (knownA : initial.regs.get? .x10 = some a)
    (knownB : initial.regs.get? .x11 = some b) (knownTarget : initial.regs.get? .x12 = some target)
    (knownLink : initial.regs.get? .x1 = some returnAddress)
    (returnEven : Sail.BitVec.access returnAddress 0 = 0#1)
    (grants : ∀ j < 32, authorized leaseA leaseB leaseT (a + BitVec.ofNat 64 j) ∧
      authorized leaseA leaseB leaseT (b + BitVec.ofNat 64 j) ∧
      authorized leaseA leaseB leaseT (target + BitVec.ofNat 64 j)) :
    ∃ final, FramedReplay base initial (callTrace base a b target mapping) final ∧
      Preserves initial final ∧ final.regs.get? .PC = some returnAddress ∧
      final.regs.get? .x10 = some (Reference.Closer.compare
        (Reference.Closer.pack (fun i => mapping.byteAt (a + BitVec.ofNat 64 i)) 0 32)
        (Reference.Closer.pack (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) 0 32)
        (Reference.Closer.pack (fun i => mapping.byteAt (target + BitVec.ofNat 64 i)) 0 32)) := by
  let start := writeAdvanced base 0 initial .x5 0#64
  have atEntry : initial.regs.get? .PC = some (sitePC base 0) := by
    change initial.regs.get? .PC = some (base + 0#64)
    simpa using entryPC
  obtain ⟨setup, frame⟩ := write_advance_step env 0 (Preserves.refl initial) atEntry
    .x5 0#64 rfl (by decide) (run_start _)
  have startA : start.regs.get? .x10 = some a := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, knownA]
  have startI : start.regs.get? .x5 = some (BitVec.ofNat 64 0) := by
    simp (config := {decide := true}) only [start, writeAdvanced, prepared, read_put_other, read_put]
  obtain ⟨final, tail, kept, returned, value⟩ := loop_run env a b target 0 32 (by decide) frame
    (written_pc base 0 1 initial .x5 0#64 (by decide)) startA
      ((frame.registers .x11 rfl).trans knownB) ((frame.registers .x12 rfl).trans knownTarget) startI
      grants returnAddress knownLink returnEven
  exact ⟨_, setup.trans tail, frame.trans kept, returned,
    value.trans (congrArg some (Reference.Closer.compare_bytes _ _ _).symm)⟩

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

private theorem loop_bound (base a b target : Address) (l r : Nat → BitVec 8) (i n : Nat) :
    (loopTrace base a b target l r i n).length ≤ 12 * n + 2 := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    by_cases equal : l i = r i
    · simp only [loopTrace, equal, if_true, List.length_append]
      have bound := ih (i + 1)
      change 9 + (3 + (loopTrace base a b target l r (i + 1) n).length) ≤ 12 * (n + 1) + 2
      omega
    · simp only [loopTrace, equal, if_false, List.length_append]
      change 9 + 2 ≤ 12 * (n + 1) + 2
      omega

theorem callTrace_bound (base a b target : Address) (mapping : LinuxMapping) :
    (callTrace base a b target mapping).length ≤ 387 := by
  have count := loop_bound base a b target
    (fun i => mapping.byteAt (a + BitVec.ofNat 64 i))
    (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) 0 32
  change (loopTrace base a b target (fun i => mapping.byteAt (a + BitVec.ofNat 64 i))
    (fun i => mapping.byteAt (b + BitVec.ofNat 64 i)) 0 32).length + 1 ≤ 387
  omega

private theorem loop_reads (base a b target : Address) (l r : Nat → BitVec 8) (i n : Nat)
    (span : i + n ≤ 32) (read : Address)
    (found : read ∈ (loopTrace base a b target l r i n).filterMap Observation.data) :
    ∃ j < 32, read = a + BitVec.ofNat 64 j ∨ read = b + BitVec.ofNat 64 j ∨
      read = target + BitVec.ofNat 64 j := by
  induction n generalizing i with
  | zero => simp [loopTrace, equalTrace, observationAt] at found
  | succ n ih =>
    have bound : i < 32 := by omega
    by_cases equal : l i = r i
    · simp only [loopTrace, equal, if_true, List.filterMap_append] at found
      rcases List.mem_append.mp found with head | tail
      · exact ⟨i, bound, by simpa [scanTrace, observationAt] using head⟩
      · have saved : read ∈ (loopTrace base a b target l r (i + 1) n).filterMap Observation.data := by
          simpa [advanceTrace, observationAt] using tail
        exact ih (i + 1) (by omega) saved
    · simp only [loopTrace, equal, if_false, List.filterMap_append] at found
      have head : read ∈ (scanTrace base a b target i).filterMap Observation.data := by
        simpa [unequalTrace, observationAt] using found
      exact ⟨i, bound, by simpa [scanTrace, observationAt] using head⟩

theorem callTrace_reads (base a b target : Address) (m : LinuxMapping) (read : Address)
    (found : read ∈ (callTrace base a b target m).filterMap Observation.data) :
    ∃ i < 32, read = a + BitVec.ofNat 64 i ∨ read = b + BitVec.ofNat 64 i ∨
      read = target + BitVec.ofNat 64 i :=
  loop_reads base a b target (fun i => m.byteAt (a + BitVec.ofNat 64 i))
    (fun i => m.byteAt (b + BitVec.ofNat 64 i)) 0 32 (by decide) read found

theorem loopTrace_congr (base a b target : Address) (l r l' r' : Nat → BitVec 8) (i n : Nat)
    (words : ∀ j, i ≤ j → j < i + n → l j = l' j ∧ r j = r' j) :
    loopTrace base a b target l r i n = loopTrace base a b target l' r' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨left, right⟩ := words i (by omega) (by omega)
    simp only [loopTrace, left, right, ih (i + 1) (fun j lo hi => words j (by omega) (by omega))]

end Discv5.Model.Closer.RISCV64
