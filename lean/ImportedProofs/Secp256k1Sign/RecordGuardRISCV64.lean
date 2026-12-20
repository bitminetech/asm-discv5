import ImportedProofs.Secp256k1Sign.RecordPublicRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 36000
set_option maxHeartbeats 2800000

def guardOps (off : Nat) (start limit exit : Addr) (dst : BitVec 5) : List (Nat × StepOp) :=
  [(off,ordinary ⟨.addi 5 2 start,4⟩),(off+4,.core (.core (.core (.sub dst 10 5)))),
   (off+8,ordinary ⟨.addi 10 0 4,2⟩),(off+10,ordinary ⟨.addi 17 0 limit,4⟩),
   (off+14,ordinary ⟨.branch .ltu 17 dst exit,4⟩)]

def payloadGuard := guardOps 0x5e 112 233 142 18
def recordGuard := guardOps 0xd8 1920 300 20 12

theorem guard_decode (l : LinkLayout) :
    (slice l 33 5).map projectAt = payloadGuard.map expectedAt ∧
    (slice l 69 5).map projectAt = recordGuard.map expectedAt := by
  cases l <;> exact ⟨rfl,rfl⟩

private theorem keep (q : CPU) (pc : Addr) (r : BitVec 5) :
    ({q with pc := pc} : CPU).reg r = q.reg r := rfl

private theorem next (q : CPU) (r : BitVec 5) :
    (q.advance 4).reg r = q.reg r := rfl

variable {s : CPU} {l : LinkLayout} {n : Nat}

theorem payload_guard (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0x5e) (small : n ≤ 1353)
    (cursor : s.reg 10 = s.reg 2 + 112 + BitVec.ofNat 64 n) :
    let t := execute payloadGuard s
    LogicalLocalPath l (linkedAddress l) s (slice l 33 5) t ∧
      t.pc = linkedAddress l + (if 233 < n then 0xfa else 0x70) ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = 4 ∧ t.reg 18 = BitVec.ofNat 64 n := by
  have ready : Follows (linkedAddress l) payloadGuard s := by
    refine ⟨pc,.inl rfl,?_,.inl rfl,?_,.inl rfl,?_,.inl rfl,?_,.inl rfl,trivial⟩
    · change s.pc + 4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change s.pc + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 2 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 2 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (guard_decode l).1 ready,?_⟩
  let a := (s.advance 4).put 5 (s.reg 2 + 112)
  let b := (a.advance 4).put 18 (a.reg 10 - a.reg 5)
  let c := (b.advance 2).put 10 (b.reg 0 + 4)
  let q := (c.advance 4).put 17 (c.reg 0 + 233)
  have sub : a.reg 10 - a.reg 5 = BitVec.ofNat 64 n := by
    simp (config := {decide := true}) [a,CPU.reg,CPU.put,CPU.advance] at cursor ⊢
    rw [cursor];bv_omega
  have size : q.reg 18 = BitVec.ofNat 64 n := by
    simp (config := {decide := true}) [q,c,b,CPU.reg,CPU.put,CPU.advance] at sub ⊢
    exact sub
  have regs : q.reg 2 = s.reg 2 ∧ q.reg 9 = s.reg 9 ∧ q.reg 10 = 4 := by
    simp (config := {decide := true}) [q,c,b,a,CPU.reg,CPU.put,CPU.advance]
  have cmp : Branch.taken .ltu (q.reg 17) (q.reg 18) = decide (233 < n) := by
    have limit : q.reg 17 = 233 := by
      simp (config := {decide := true}) [q,CPU.reg,CPU.put,CPU.advance]
    rw [size,limit]
    change decide (233 < n % 18446744073709551616) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have run : execute payloadGuard s =
      if Branch.taken .ltu (q.reg 17) (q.reg 18) then
        {q with pc := q.pc + 142} else q.advance 4 := rfl
  rw [run,cmp]
  by_cases big : 233 < n
  · simp only [decide_eq_true big,if_true,if_pos big,keep]
    refine ⟨?_,rfl,regs.1,regs.2.1,regs.2.2,size⟩
    change s.pc + 4 + 4 + 2 + 4 + 142 = _
    simp [pc,BitVec.add_assoc]
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big,next]
    refine ⟨?_,rfl,regs.1,regs.2.1,regs.2.2,size⟩
    change s.pc + 4 + 4 + 2 + 4 + 4 = _
    simp [pc,BitVec.add_assoc]

theorem record_guard (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xd8) (small : n ≤ 1353)
    (cursor : s.reg 10 = s.reg 2 + 1920 + BitVec.ofNat 64 n) :
    let t := execute recordGuard s
    LogicalLocalPath l (linkedAddress l) s (slice l 69 5) t ∧
      t.pc = linkedAddress l + (if 300 < n then 0xfa else 0xea) ∧ t.mem = s.mem ∧
      t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = 4 ∧ t.reg 12 = BitVec.ofNat 64 n := by
  have ready : Follows (linkedAddress l) recordGuard s := by
    refine ⟨pc,.inl rfl,?_,.inl rfl,?_,.inl rfl,?_,.inl rfl,?_,.inl rfl,trivial⟩
    · change s.pc + 4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change s.pc + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 2 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 2 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (guard_decode l).2 ready,?_⟩
  let a := (s.advance 4).put 5 (s.reg 2 + 1920)
  let b := (a.advance 4).put 12 (a.reg 10 - a.reg 5)
  let c := (b.advance 2).put 10 (b.reg 0 + 4)
  let q := (c.advance 4).put 17 (c.reg 0 + 300)
  have sub : a.reg 10 - a.reg 5 = BitVec.ofNat 64 n := by
    simp (config := {decide := true}) [a,CPU.reg,CPU.put,CPU.advance] at cursor ⊢
    rw [cursor];bv_omega
  have size : q.reg 12 = BitVec.ofNat 64 n := by
    simp (config := {decide := true}) [q,c,b,CPU.reg,CPU.put,CPU.advance] at sub ⊢
    exact sub
  have regs : q.reg 2 = s.reg 2 ∧ q.reg 9 = s.reg 9 ∧ q.reg 10 = 4 := by
    simp (config := {decide := true}) [q,c,b,a,CPU.reg,CPU.put,CPU.advance]
  have cmp : Branch.taken .ltu (q.reg 17) (q.reg 12) = decide (300 < n) := by
    have limit : q.reg 17 = 300 := by
      simp (config := {decide := true}) [q,CPU.reg,CPU.put,CPU.advance]
    rw [size,limit]
    change decide (300 < n % 18446744073709551616) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have run : execute recordGuard s =
      if Branch.taken .ltu (q.reg 17) (q.reg 12) then
        {q with pc := q.pc + 20} else q.advance 4 := rfl
  rw [run,cmp]
  by_cases big : 300 < n
  · simp only [decide_eq_true big,if_true,if_pos big,keep]
    refine ⟨?_,rfl,regs.1,regs.2.1,regs.2.2,size⟩
    change s.pc + 4 + 4 + 2 + 4 + 20 = _
    simp [pc,BitVec.add_assoc]
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big,next]
    refine ⟨?_,rfl,regs.1,regs.2.1,regs.2.2,size⟩
    change s.pc + 4 + 4 + 2 + 4 + 4 = _
    simp [pc,BitVec.add_assoc]

end Discv5.RecordBuild.RISCV64
