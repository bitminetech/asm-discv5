import ImportedProofs.Discv5MessageDecrypt.X86_64.Schedule

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.AES128CTR.X86_64 (ctrAccesses)

def prologueTrace (base stack header packet : Val) : List Event :=
  traceRows base [
     (0, save .rbx 1, [⟨true, stack - 8#64, 8⟩]), (1, save .rbp 1, [⟨true, stack - 16#64, 8⟩]),
     (2, save .r12 2, [⟨true, stack - 24#64, 8⟩]), (4, save .r13 2, [⟨true, stack - 32#64, 8⟩]),
     (6, save .r14 2, [⟨true, stack - 40#64, 8⟩]), (8, save .r15 2, [⟨true, stack - 48#64, 8⟩]),
     (10, reserve, []), (17, move .rbx .rdi, []), (20, move .rbp .rsi, []),
     (23, move .r12 .rdx, []), (26, move .r13 .rcx, []),
     (29, loadWord .r14 .rbx 544 7, [⟨false, header + 544#64, 8⟩]),
     (36, loadWord .r15 .r12 16 5, [⟨false, packet + 16#64, 8⟩])]

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

theorem prologue_trace (s : Cpu) (live : s.ms = none) :
    linearTrace prologue s = prologueTrace s.rip s.regs.rsp s.regs.rdi s.regs.rdx := by
  simp only [linearTrace, prologue, step_save, step_reserve, step_move, step_loadWord, live,
    prologueTrace, traceRows, List.map_cons, List.map_nil]
  simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, save, reserve, move, loadWord, adr,
    Ea.addr, Ea.offset, dataAccesses, operandAccess, Size.bytes, Regs.set, Regs.get_set_ne, Regs.get, BitVec.add_assoc, BitVec.sub_sub]

def guardTrace (pc : Val) (short : Bool) : List Event :=
  traceRows pc ([(0, subtractCounts, []), (3, borrowBranch, []),
    (5, compareMinimum, []), (9, shortBranch, [])] ++
    if short then [] else [(11, compareMaximum, []), (18, longBranch, [])])

private theorem guard_trace (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 97#64) = true)
    (noBorrow : (s.regs.get .r14).toNat ≤ (s.regs.get .r15).toNat) :
    linearTrace (guardInstructions s) s =
      guardTrace s.rip (decide ((s.regs.get .r15 - s.regs.get .r14).toNat < 17)) := by
  let sub : Cpu := {s with
    regs := s.regs.set .r15 (s.regs.get .r15 - s.regs.get .r14)
    flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .r14) s.flags
    rip := s.rip + 3#64}
  have subEq : step subtractCounts s = sub := subtract_state s live
  have target1 : canonical (sub.rip + 2#64 + 92#64) = true := by
    simpa [sub, BitVec.add_assoc] using target
  have noOverflow : Cc.b.eval sub.flags ≠ true := by
    rw [show sub.flags = _ from rfl, borrow_flag]
    exact fun hit => Nat.not_lt_of_ge noBorrow (of_decide_eq_true hit)
  let fall : Cpu := {sub with rip := s.rip + 5#64}
  have fallEq : step borrowBranch sub = fall := by
    change step ⟨.jcc .b 92#64, 2⟩ sub = _
    rw [conditional_state sub live .b 92#64 target1, if_neg noOverflow]
    simp [fall, sub, BitVec.add_assoc]
  let cmp : Cpu := {fall with
    flags := Flags.sub .q (s.regs.get .r15 - s.regs.get .r14) 17#64 fall.flags
    rip := s.rip + 9#64}
  have cmpEq : step compareMinimum fall = cmp := by
    change step ⟨.bin .cmp .q (.reg .r15) (.imm 17#64), 4⟩ fall = _
    have fallLive : fall.ms = none := live
    rw [cmp_guard_state fall fallLive]
    simp [cmp, fall, sub, BitVec.add_assoc]
  have shortEq : Cc.b.eval cmp.flags = decide ((s.regs.get .r15 - s.regs.get .r14).toNat < 17) := by
    rw [show cmp.flags = _ from rfl, borrow_flag]
    rfl
  have target2 : canonical (cmp.rip + 2#64 + 86#64) = true := by
    simpa [cmp, BitVec.add_assoc] using target
  rw [guardInstructions, subEq, if_neg noOverflow, fallEq, cmpEq]
  by_cases short : (s.regs.get .r15 - s.regs.get .r14).toNat < 17
  · rw [shortEq, decide_eq_true short, if_pos (show true = true from rfl)]
    simp only [linearTrace, subEq, fallEq, cmpEq]
    simp [guardTrace, traceRows, sub, fall, cmp]
    and_intros <;> rfl
  · have fallAgain : step shortBranch cmp = {cmp with rip := s.rip + 11#64} := by
      change step ⟨.jcc .b 86#64, 2⟩ cmp = _
      rw [conditional_state cmp live .b 86#64 target2, shortEq, if_neg (by simpa using short)]
      simp [cmp, BitVec.add_assoc]
    simp only [shortEq, decide_eq_false short, Bool.false_eq_true, if_false]
    simp only [linearTrace, subEq, fallEq, cmpEq, fallAgain]
    have maximum := cmp_guard_state ({cmp with rip := s.rip + 11#64}) live 1304#64 7
    change step compareMaximum _ = _ at maximum
    rw [maximum]
    simp [guardTrace, traceRows, sub, fall, cmp, BitVec.add_assoc]
    and_intros <;> rfl

theorem prefix_trace {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s : Cpu} {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {events : List Event}
    (trace : events = linearTrace prologue s ++ linearTrace (guardInstructions (executeLinear prologue s))
      (executeLinear prologue s))
    (fields : AfterPrologue s (executeLinear prologue s) base packet header) :
    events = prologueTrace base s.regs.rsp s.regs.rdi s.regs.rdx ++
      guardTrace (base + 41#64) (decide ((sealed packet.bytes header).size < 17)) := by
  obtain ⟨_, _, decoded⟩ := h.matching
  have bound : ((executeLinear prologue s).regs.get .r14).toNat ≤
      ((executeLinear prologue s).regs.get .r15).toNat := by
    rw [fields.headerCount, fields.packetCount]
    exact decoded.associated_bounds.2.2
  have target : canonical ((executeLinear prologue s).rip + 97#64) = true := by
    rw [fields.pc, BitVec.add_assoc]
    exact (h.codeRights.code 138 (by rw [chunks_length]; decide)).1
  rw [trace, prologue_trace s h.live, h.pc, guard_trace _ fields.live target bound, fields.pc,
    BitVec.toNat_sub_of_le bound, fields.packetCount, fields.headerCount, decoded.sealed_size.1]

end Discv5.MessageDecrypt.X86_64
