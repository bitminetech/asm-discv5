import Proofs.Discv5ShellNowX86_64LinuxMemory

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ENREndpoint.X86_64 (writeN_frame)

set_option linter.unusedSimpArgs false

private theorem offsetDistinct (base : Val) {a b : Nat}
    (la : a < 2^64) (lb : b < 2^64) (different : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro same
  have nat := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  exact different (by simpa [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] using nat)

theorem writtenByte (m : Mem) (p v : Val) (n i : Nat) (fit : i < n) (bounded : n ≤ 8) :
    (m.writeN p v n).read (p + BitVec.ofNat 64 i) = v.extractLsb' (8*i) 8 := by
  induction n generalizing m p v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]
      change ((m.write p (v.setWidth 8)).writeN (p + 1) (v >>> 8) n).read p = _
      rw [writeN_frame, Mem.read_write_same]
      · exact BitVec.eq_of_getLsbD_eq (by intro k hk; simp [BitVec.getLsbD_extractLsb', hk])
      · intro k hk
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        simpa using offsetDistinct p (a := 0) (b := 1+k) (by decide) (by omega) (by omega)
    | succ i =>
      have next : p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
      rw [← next]
      change ((m.write p (v.setWidth 8)).writeN (p + 1) (v >>> 8) n).read
        (p + 1 + BitVec.ofNat 64 i) = _
      rw [ih _ _ _ _ (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
      congr 1
      omega

theorem readByte (m : Mem) (p : Val) (n i k : Nat)
    (fit : i < n) (bounded : n ≤ 8) (hk : k < 8) :
    (m.readN p n).getLsbD (8*i+k) = (m.read (p + BitVec.ofNat 64 i)).getLsbD k := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    cases i with
    | zero =>
      simp [hk, show k < 64 by omega]
    | succ i =>
      have small : ¬8*(i+1)+k < 8 := by omega
      have decr : 8*(i+1)+k-8 = 8*i+k := by omega
      have within : 8 * (i + 1) + k < 64 := by omega
      simp only [within, decide_true, small, decide_false, Bool.not_false, Bool.true_and, decr,
        BitVec.getLsbD_of_ge (m.read p) _ (by omega : 8 ≤ 8 * (i+1) + k), Bool.or_false]
      rw [ih _ i (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm]

theorem readWritten (m : Mem) (p v : Val) :
    (m.writeSize .q p v).readSize .q p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have decomp : 8*(bit/8)+bit%8 = bit := by omega
  rw [← decomp]
  unfold Mem.readSize Mem.writeSize
  rw [readByte _ _ _ _ _ (by change bit/8 < 8; omega) (by decide) (Nat.mod_lt _ (by decide)),
    writtenByte _ _ _ _ _ (by change bit/8 < 8; omega) (by decide),
    BitVec.getLsbD_extractLsb']
  simp [Nat.mod_lt bit (by decide : 0 < 8)]

theorem readWriteApart (m : Mem) (p q v : Val)
    (apart : ∀ i < 8, ∀ j < 8, p + BitVec.ofNat 64 i ≠ q + BitVec.ofNat 64 j) :
    (m.writeSize .q q v).readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr
  intro i fit
  exact writeN_frame m q _ v 8 (apart i fit)

theorem readClockAt (original : Mem) (pointer : Val) (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let m := (ClockCompletion.sample sample saved).writeMemory pointer original
    m.readSize .q pointer = sample.seconds ∧
    m.readSize .q (pointer + 8) = sample.nanoseconds := by
  dsimp only [ClockCompletion.writeMemory]
  refine ⟨?_, readWritten _ _ _⟩
  rw [readWriteApart, readWritten]
  intro i hi j hj
  rw [BitVec.add_assoc, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact offsetDistinct _ (by omega) (by omega) (by omega)

theorem readClock (s : Cpu) (sample : Discv5.ShellNow.Timespec) (saved : Val) :
    let m := (ClockCompletion.sample sample saved).writeMemory s.regs.rsp s.mem
    m.readSize .q s.regs.rsp = sample.seconds ∧
    m.readSize .q (s.regs.rsp + 8) = sample.nanoseconds :=
  readClockAt s.mem s.regs.rsp sample saved

end Discv5.ShellNow.X86_64.Linux
