import Proofs.Discv5ENRTextDecodeARM64Class
import Proofs.Discv5ENRTextDecodeARM64Memory

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def validationTrace (base pointer : Address) : List (BitVec 8) → List Access
  | [] => plainTrace base [76, 80]
  | byte :: tail => plainTrace base [76, 80] ++ [read base 84 pointer 1, plain base 88] ++
    validationClassTrace base byte ++
    if (alphabet byte).isSome then validationTrace base (pointer + 1#64) tail else []

private theorem inc_address (base : Address) (i : Nat) :
    base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem validate_loop {base p : Address} (n : Nat) :
    ∀ (i : Nat) (s : State), Cursor base 19 s →
      i + n < 2^64 → reg s 2 = p → reg s 3 = BitVec.ofNat 64 (i + n) →
      reg s 10 = BitVec.ofNat 64 i →
      (∀ j < n, s.mem.canRead (p + BitVec.ofNat 64 (i + j)) 1 = true) →
      let data := readBytes s.mem (p + BitVec.ofNat 64 i) n
      ∃ t, Retires base s (validationTrace base (p + BitVec.ofNat 64 i) data) t ∧
        Cursor base (if (data.mapM alphabet).isSome then 85 else 84) t ∧
        t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧
        reg t 2 = p ∧ reg t 3 = BitVec.ofNat 64 (i + n) := by
  induction n with
  | zero =>
    intro i s start size pointer count index loan
    let a := (s.setPState (AddWithCarry64 (reg s 10) (~~~(reg s 3)) true).2).setPC (sitePC base 20)
    obtain ⟨ra, ca⟩ := step_19 start
    have taken : ConditionHolds .CS a.pstate = true := by
      change ConditionHolds .CS (AddWithCarry64 (reg s 10) (~~~(reg s 3)) true).2 = true
      rw [compare_cs64, count, index]
      simp
    obtain ⟨rb, cb⟩ := branch ca 85 21 .CS 260 rfl rfl rfl true taken
    exact ⟨a.setPC (sitePC base 85), ra.trans rb, cb, rfl, rfl, rfl, pointer, count⟩
  | succ n ih =>
    intro i s start size pointer count index loan
    let addr := p + BitVec.ofNat 64 i
    let byte := s.mem.read8 addr
    let a := (s.setPState (AddWithCarry64 (reg s 10) (~~~(reg s 3)) true).2).setPC (sitePC base 20)
    obtain ⟨ra, ca⟩ := step_19 start
    have taken : ConditionHolds .CS a.pstate = false := by
      change ConditionHolds .CS (AddWithCarry64 (reg s 10) (~~~(reg s 3)) true).2 = false
      rw [compare_cs64, count, index, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
      simp
    let b := a.setPC (sitePC base 21)
    obtain ⟨rb, cb⟩ := branch ca 85 21 .CS 260 rfl rfl rfl false taken
    have allowed : b.mem.canRead addr 1 = true := by simpa [addr] using loan 0 (by omega)
    let c := set b 11 (byte.zeroExtend 64) (sitePC base 22)
    have location : reg b 2 + reg b 10 = addr := by change reg s 2 + reg s 10 = _; rw [pointer,index]
    obtain ⟨rc, cc⟩ := validate_load cb addr location allowed
    let d := set c 10 (reg c 10 + 1#64) (sitePC base 23)
    obtain ⟨rd, cd⟩ := step_22 cc
    have known : reg d 11 = byte.zeroExtend 64 := by
      dsimp only [d,c]
      simp (discharger := decide) only [reg_set_same,reg_set_other]
    obtain ⟨e, re, ce, em, e0, e1, e2, e3, e10⟩ := validate_class cd byte known
    have em' : e.mem = s.mem := em
    have e0' : reg e 0 = reg s 0 := by
      rw [e0]
      simp (discharger := decide) only [reg_set_other, reg_pc,reg_flags]
    have e1' : reg e 1 = reg s 1 := by
      rw [e1]
      simp (discharger := decide) only [reg_set_other, reg_pc,reg_flags]
    have e2' : reg e 2 = p := by
      rw [e2]
      simpa (discharger := decide) only [reg_set_other, reg_pc,reg_flags] using pointer
    have e3' : reg e 3 = BitVec.ofNat 64 (i + (n + 1)) := by
      rw [e3]
      simpa (discharger := decide) only [reg_set_other, reg_pc,reg_flags] using count
    have e10' : reg e 10 = BitVec.ofNat 64 (i + 1) := by
      rw [e10]
      simp (discharger := decide) only [reg_set_same,reg_set_other,reg_pc,reg_flags,index,BitVec.ofNat_add]
    have initial := ra.trans (rb.trans (rc.trans (rd.trans re)))
    cases ch : alphabet byte with
    | none =>
      refine ⟨e, ?_, ?_, em', e0', e1', e2', e3'⟩
      · change Retires base s (validationTrace base addr (byte :: _)) e
        simpa only [validationTrace, plainTrace, List.map_cons, List.map_nil, ch, Option.isSome_none,
          if_false, Bool.false_eq_true, List.append_nil, List.append_assoc] using initial
      · change Cursor base (if ((byte :: readBytes s.mem (addr + 1#64) n).mapM alphabet).isSome then 85 else 84) e
        simpa only [List.mapM_cons, ch, Option.isSome_none, Bool.false_eq_true, if_false,
          bind, Option.bind] using ce
    | some code =>
      have ce19 : Cursor base 19 e := by simpa [ch] using ce
      have sum : i + (n + 1) = i + 1 + n := by omega
      have nextLoan : ∀ j < n, e.mem.canRead (p + BitVec.ofNat 64 (i + 1 + j)) 1 = true := by
        intro j hj
        rw [em',show i + 1 + j = i + (j + 1) by omega]
        exact loan _ (by omega)
      obtain ⟨t, tail, ct, tm, t0, t1, t2, t3⟩ := ih (i+1) e ce19 (by omega) e2' (sum ▸ e3') e10' nextLoan
      rw [em', ← inc_address p i] at tail ct
      refine ⟨t, ?_, ?_, tm.trans em', t0.trans e0', t1.trans e1', t2, sum.symm ▸ t3⟩
      · change Retires base s (validationTrace base addr (byte :: _)) t
        simpa only [validationTrace, plainTrace, List.map_cons, List.map_nil, ch, Option.isSome_some,
          if_true, List.append_assoc, addr] using initial.trans tail
      · change Cursor base (if ((byte :: readBytes s.mem (addr + 1#64) n).mapM alphabet).isSome then 85 else 84) t
        cases htail : (readBytes s.mem (addr + 1#64) n).mapM alphabet <;>
          simpa [List.mapM_cons, ch, htail, addr] using ct

theorem validate_all {base p : Address} {s : State} (n : Nat) (start : Cursor base 19 s)
    (bound : n < 2^64) (pointer : reg s 2 = p) (count : reg s 3 = BitVec.ofNat 64 n)
    (zero : reg s 10 = 0#64) (loan : ∀ j < n, s.mem.canRead (p + BitVec.ofNat 64 j) 1 = true) :
    let data := readBytes s.mem p n
    ∃ t, Retires base s (validationTrace base p data) t ∧
      Cursor base (if (data.mapM alphabet).isSome then 85 else 84) t ∧
      t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = p ∧
      reg t 3 = BitVec.ofNat 64 n := by
  simpa only [Nat.zero_add, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    validate_loop (base := base) (p := p) n 0 s start (by simpa using bound) pointer
      (by simpa using count) zero (by simpa using loan)

end Discv5.ENRTextDecode.ARM64
