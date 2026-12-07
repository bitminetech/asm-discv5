import Models.RISCV64LinuxRAM
import LeanRV64D.InstsEnd

namespace Discv5.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RAMMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_read (m : RAMMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM RAMMachine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem read_put (m : RAMMachine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := by
  simp [put]

theorem read_put_other (m : RAMMachine) (r q : Register) (v : RegisterType r) (neq : q ≠ r) :
    (put m r v).regs.get? q = m.regs.get? q := by
  unfold put
  rw [Std.ExtDHashMap.get?_insert]
  simp [Ne.symm neq]

theorem run_next_pc (s : RAMMachine) (pc : Address) :
    (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl

theorem run_tick (s : RAMMachine) (pc : Address) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

theorem permit_jump (s : RAMMachine) (target : Address)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, run_next_pc, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

/-- Construct successful pinned Sail instruction fetch bytes from the OS/physical-RAM grant. -/
theorem fetch_bytes_from_RAM {mapping : LinuxMapping} {s : RAMMachine} {a : Address}
    {width : Nat} (start : Address) (ram : OrdinaryRead mapping s a width (.InstructionFetch ())) :
    (fetch_bytes start a width).run s = .ok (.FetchBytes_Success (mappedBytes mapping a width)) s := by
  obtain ⟨physical, addr, read⟩ := ram.mapped
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

/-- Stitch the aligned word or halfword fetch granules using the pinned Sail fetch operation.
The caller supplies the granted granules from the stable executable virtual mapping. -/
theorem fetch_from_granules (s : RAMMachine) (pc : Address) (half : BitVec 16) (high : BitVec 16)
    (atPC : s.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
      (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (high ++ half)) s)
    (low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
      (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success half) s)
    (upper : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC half = false →
      (fetch_bytes pc (pc + 2#64) 2).run s = .ok (.FetchBytes_Success high) s) :
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  have readPC := run_read s .PC pc atPC
  have ziccif : (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  have upperAddress : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have first : Sail.BitVec.extractLsb (high ++ half) 15 0 = half :=
    BitVec.extractLsb'_append_eq_right
  cases h : is_aligned_vaddr (.Virtaddr pc) 4
  · specialize low h
    cases short : isRVC half
    · specialize upper h short
      simp only [EStateM.run] at readPC compressed ziccif low upper
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, low, upperAddress, upper, short, Functions.not]
    · simp only [EStateM.run] at readPC compressed ziccif low
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, low, short, Functions.not]
  · specialize word h
    simp only [EStateM.run] at readPC compressed ziccif word
    cases short : isRVC half <;>
      simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, aligned,
        compressed, ziccif, h, word, first, short, Functions.not]

theorem run_jump_back_16 (s : RAMMachine) (pc next : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc - 16#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 2097136 (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc - 16#64)) := by
  have sign : (sign_extend (m := 64) (2097136 : BitVec 21)) = 18446744073709551600#64 := by
    decide +kernel
  have offset : pc + 18446744073709551600#64 = pc - 16#64 := by
    rw [BitVec.sub_eq_add_neg]
    apply congrArg (pc + ·)
    decide +kernel
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign, offset,
    permit_jump s _ aligned compressed, zeroWrite]

theorem run_link_return (s : RAMMachine) (target next : Address)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPad]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

theorem halfword_aligned_of_toNat (address : Address) (even : address.toNat % 2 = 0) :
    Sail.BitVec.access address 0 = 0#1 := by
  change BitVec.ofBool (address.getLsbD 0) = 0#1
  have bit : address.getLsbD 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
  rw [bit]
  rfl

theorem word_aligned_of_toNat (address : Address) :
    is_aligned_vaddr (.Virtaddr address) 4 = decide (address.toNat % 4 = 0) := by
  change (Int.tmod (Int.ofNat address.toNat) 4 == 0) = _
  have remainder : (Int.ofNat address.toNat).tmod 4 = Int.ofNat (address.toNat % 4) :=
    (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat address.toNat) (b := 4)
      (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
  rw [remainder]
  apply Bool.eq_iff_iff.mpr
  exact (beq_iff_eq.trans Int.ofNat_eq_zero).trans (Iff.of_eq decide_eq_true_eq.symm)

theorem mappedBytes_two (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 2 = mapping.byteAt (a + 1#64) ++ mapping.byteAt a := rfl

theorem mappedBytes_four (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 4 = mappedBytes mapping (a + 2#64) 2 ++ mappedBytes mapping a 2 := by
  simp only [mappedBytes, BitVec.add_assoc]
  change ((mapping.byteAt (a + 3#64) ++ mapping.byteAt (a + 2#64)) ++
    mapping.byteAt (a + 1#64)) ++ mapping.byteAt a =
    (mapping.byteAt (a + 3#64) ++ mapping.byteAt (a + 2#64)) ++
      (mapping.byteAt (a + 1#64) ++ mapping.byteAt a)
  exact BitVec.append_assoc'.symm

end Discv5.RISCV64.LinuxRAM
