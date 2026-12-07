import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer)

def spillTrace (s : Machine) (base : Address) : Nat → List Access
  | 0 => []
  | n + 1 =>
    if h : n < 13 then
      spillTrace s base n ++ [observe (slotPC base n) (siteAt ⟨n + 1, by omega⟩) (slotAddress s n)]
    else spillTrace s base n

theorem spill_path {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (bound : n ≤ 13) :
    BodyReplay base (link s) (allocation s base) (spillTrace s base n) (pushState p s base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have fit : n < 13 := by omega
    let j : Fin 36 := ⟨n + 1, by omega⟩
    have observedAddress : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
      have scalar := (spill_opcode n fit j rfl).2.2
      unfold effectiveAddress
      rw [scalar]
      change stackPointer (pushState p s base n) + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      have sp : stackPointer (pushState p s base n) = (stack s).base := by
        unfold stackPointer
        rw [push_sp]
        rfl
      rw [sp]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    have next := spill_one entry n fit
    change BodyReplay base (link s) (pushState p s base n)
      [observe (slotPC base n) (siteAt j) (effectiveAddress (pushState p s base n) (siteAt j))]
      (pushState p s base (n + 1)) at next
    rw [observedAddress] at next
    simpa only [spillTrace, dif_pos fit] using (ih (by omega)).append next

def prepared (p : Placement) (s : Machine) (base : Address) : Machine :=
  put (put (put (pushState p s base 13) .nextPC (base + 32#64)) .x10 (localId s).base)
    .PC (base + 32#64)

def entered (p : Placement) (s : Machine) (base : Address) : Machine :=
  put (put (put (prepared p s base) .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem prepared_frame {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Frame p s (prepared p s base) :=
  (((prologue_frame entry 13 (by decide)).put .nextPC _ (by decide)).put .x10 _ (by decide)).put .PC _ (by decide)

theorem entered_frame {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Frame p s (entered p s base) :=
  (((prepared_frame entry).put .nextPC _ (by decide)).put .x1 _ (by decide)).put .PC _ (by decide)

theorem entered_pc (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .PC = some (target base) := read_put _ _ _

theorem entered_left (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x10 = some (localId s).base := by
  unfold entered prepared
  rw [read_put_other _ .PC .x10 _ (by decide), read_put_other _ .x1 .x10 _ (by decide),
    read_put_other _ .nextPC .x10 _ (by decide), read_put_other _ .PC .x10 _ (by decide), read_put]

theorem entered_link (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x1 = some (resume base) := by
  unfold entered
  rw [read_put_other _ .PC .x1 _ (by decide), read_put]

theorem entered_sp (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x2 = some (stack s).base := by
  unfold entered prepared
  rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .x1 .x2 _ (by decide),
    read_put_other _ .nextPC .x2 _ (by decide), read_put_other _ .PC .x2 _ (by decide),
    read_put_other _ .x10 .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide), push_sp]

theorem target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (target base).toNat = base.toNat - 6688 := BitVec.toNat_sub_of_le entry.calleeBelow

def invokeTrace (base : Address) : List Access :=
  [observe (base + 28#64) (siteAt 14) 0, observe (base + 32#64) (siteAt 15) 0]

theorem invoke {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : BodyReplay base (link s) (pushState p s base 13) (invokeTrace base) (entered p s base) := by
  let u := pushState p s base 13
  let preparing := put u .nextPC (base + 32#64)
  have a0 : preparing.regs.get? .x10 = some (pointer s) := by
    change (put u .nextPC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide)]
    have same : u.regs.get? .x10 = s.regs.get? .x10 := by
      have regs (n : Nat) : (pushState p s base n).regs.get? .x10 = s.regs.get? .x10 := by
        induction n with
        | zero =>
          unfold pushState allocation
          rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
            read_put_other _ _ _ _ (by decide)]
        | succ n ih =>
          unfold pushState
          rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
          exact ih
      exact regs 13
    exact same.trans entry.leftReg
  have argEffect : (executeScalar (siteAt 14).scalar).run preparing =
    .ok (.Retire_Success ()) (put preparing .x10 (localId s).base) := by
    change (executeScalar (.ITYPE (72, .Regidx 10, .Regidx 10, .ADDI))).run preparing = _
    have read : (rX_bits (.Regidx 10#5)).run preparing = .ok (pointer s) preparing := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read preparing .x10 (pointer s) a0]
    exact add_immediate _ _ _ _ read rfl
  have argNext : (put preparing .x10 (localId s).base).regs.get? .nextPC = some (base + 32#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have basePC : u.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 14).offset) :=
    push_pc p s base 13
  have readSite : base + BitVec.ofNat 64 (siteAt 14).offset + BitVec.ofNat 64 (siteAt 14).encoding.width =
      base + 32#64 := by
    change base + 28#64 + 4#64 = base + 32#64
    rw [BitVec.add_assoc]
    rfl
  have exactArg : (executeScalar (siteAt 14).scalar).run
    (put u .nextPC (base + BitVec.ofNat 64 (siteAt 14).offset + BitVec.ofNat 64 (siteAt 14).encoding.width)) =
    .ok (.Retire_Success ()) (put preparing .x10 (localId s).base) := by
    rw [readSite]
    exact argEffect
  have first := retire_at entry (prologue_frame entry 13 (by decide)) (site_mem 14) basePC exactArg argNext
  let jumpState := put (prepared p s base) .nextPC (resume base)
  have jumpPc : jumpState.regs.get? .PC = some (base + 32#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have jumpNext : jumpState.regs.get? .nextPC = some (resume base) := read_put _ _ _
  have targetEq : base + 32#64 + (-6720 : BitVec 21).signExtend 64 = target base := by
    rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have tgtAlign : Sail.BitVec.access (base + 32#64 + (-6720 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [targetEq]
    have b := entry.alignment
    apply halfword_aligned_of_toNat
    rw [target_nat entry]
    omega
  have jumpFrame : Frame p s jumpState := (prepared_frame entry).put .nextPC _ (by decide)
  have scalar := jump_link (-6720) (base + 32#64) (resume base) jumpPc jumpNext tgtAlign
    (entry.platform.profile jumpState jumpFrame.stable).1
  have scalarCorrect : (executeScalar (siteAt 15).scalar).run jumpState =
      .ok (.Retire_Success ()) (put (put jumpState .nextPC (target base)) .x1 (resume base)) := by
    rw [targetEq] at scalar
    exact scalar
  have readJump : base + BitVec.ofNat 64 (siteAt 15).offset + BitVec.ofNat 64 (siteAt 15).encoding.width =
    resume base := by
    change base + 32#64 + 4#64 = base + 36#64
    rw [BitVec.add_assoc]
    rfl
  have exactJump : (executeScalar (siteAt 15).scalar).run
    (put (prepared p s base) .nextPC
      (base + BitVec.ofNat 64 (siteAt 15).offset + BitVec.ofNat 64 (siteAt 15).encoding.width)) =
    .ok (.Retire_Success ()) (put (put jumpState .nextPC (target base)) .x1 (resume base)) := by
    rw [readJump]
    exact scalarCorrect
  have targetNext : (put (put jumpState .nextPC (target base)) .x1 (resume base)).regs.get? .nextPC =
      some (target base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have second := retire_at entry (prepared_frame entry) (site_mem 15) (read_put _ _ _) exactJump targetNext
  -- Replacing a just-written nextPC is a register write to the same cell.
  have collapsed : put jumpState .nextPC (target base) = put (prepared p s base) .nextPC (target base) := by
    unfold jumpState put
    simp
    apply Std.ExtDHashMap.ext_get?
    intro r
    by_cases hit : r = .nextPC
    · subst r
      simp only [Std.ExtDHashMap.get?_insert_self]
    · have different : Register.nextPC ≠ r := Ne.symm hit
      simp [Std.ExtDHashMap.get?_insert, different]
  rw [collapsed] at second
  exact first.append second

end Discv5.Bucket.RISCV64
