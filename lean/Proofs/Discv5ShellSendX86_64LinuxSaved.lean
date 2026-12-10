import Proofs.Discv5ShellSendX86_64LinuxSyscall

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills writeN_outside read_word_unchanged read_write_word)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def Saved (s v : Cpu) : Prop :=
  ∀ i < 6, v.mem.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)

theorem stack_byte_nat {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat)
    {n i : Nat} (space : n ≤ 192) (fits : i < n) :
    (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - n + i := by
  have max := s.regs.rsp.isLt
  have off : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have byte : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have enough : BitVec.ofNat 64 n ≤ s.regs.rsp := by
    change (BitVec.ofNat 64 n).toNat ≤ s.regs.rsp.toNat
    omega
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le enough, off, byte, Nat.mod_eq_of_lt (by omega)]

theorem slots_separate {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat)
    {x y i j : Nat} (xp : 0 < x) (yp : 0 < y) (xb : x ≤ 24) (yb : y ≤ 24)
    (distinct : x ≠ y) (first : i < 8) (second : j < 8) :
    spillAddress s x + BitVec.ofNat 64 i ≠ spillAddress s y + BitVec.ofNat 64 j := by
  intro h
  have eq := congrArg BitVec.toNat h
  change (s.regs.rsp - BitVec.ofNat 64 (8*x) + BitVec.ofNat 64 i).toNat =
    (s.regs.rsp - BitVec.ofNat 64 (8*y) + BitVec.ofNat 64 j).toNat at eq
  rw [stack_byte_nat room (by omega) (by omega), stack_byte_nat room (by omega) (by omega)] at eq
  omega

theorem saved_word {s : Cpu} (room : 192 ≤ s.regs.rsp.toNat) (n : Nat) (fit : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · calc
        _ = (spills s n).readSize .q (spillAddress s (i+1)) := by
          apply read_word_unchanged
          intro j hj
          exact writeN_outside _ _ _ _ _ (fun q hq => slots_separate room
            (by omega) (by omega) (by omega) (by omega) (by omega) hj hq)
        _ = _ := ih (by omega) (by omega)

theorem event_saved {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (n : Nat) (fit : n ≤ 3) : Saved s (afterEvent s n) := by
  intro i used
  induction n with
  | zero => exact saved_word e.stackRoom 6 (by decide) used
  | succ n ih =>
    have eq : (eventMemory s (n+1)).readSize .q (spillAddress s (i+1)) =
        (eventMemory s n).readSize .q (spillAddress s (i+1)) := by
      apply read_word_unchanged
      intro j hj
      have stack := spill_span e (n := i+1) (i := j) (by omega) (by omega) hj
      apply writeN_outside
      intro q hq same
      have event : (eventRegion s).Contains (s.regs.rdx + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 q) :=
        shift_span (r := eventRegion s) (e.regionsValid _ (by simp)) (width := 8) (by change 8*n + 8 ≤ 24; omega) q hq
      exact e.outputApart _ stack (same ▸ event)
    exact eq.trans (ih (by omega))

theorem child_saved {g : Grants} {table socket endpoint payload s v trace}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) trace v) : Saved s v := by
  rw [← child_continuation] at run
  have childFrame := (X86_64.Linux.discv5_shell_sockaddr.equal.memorySafety g (childEntry s) v trace
    (sockaddr_checks e) run).2
  intro i used
  have first : v.mem.readSize .q (spillAddress s (i+1)) =
      (childEntry s).mem.readSize .q (spillAddress s (i+1)) := by
    apply read_word_unchanged
    intro j hj
    apply childFrame
    intro inside
    change (s.regs.rsp - 184#64).toNat ≤ (spillAddress s (i+1) + BitVec.ofNat 64 j).toNat ∧
      (spillAddress s (i+1) + BitVec.ofNat 64 j).toNat < (s.regs.rsp - 184#64).toNat + 32 at inside
    have room := e.stackRoom
    have nat : (s.regs.rsp - 184#64).toNat = s.regs.rsp.toNat - 184 :=
      BitVec.toNat_sub_of_le (by change 184 ≤ s.regs.rsp.toNat; omega)
    unfold spillAddress at inside
    rw [nat, stack_byte_nat room (by omega) (by omega)] at inside
    omega
  have second : (childEntry s).mem.readSize .q (spillAddress s (i+1)) =
      (afterEvent s 3).mem.readSize .q (spillAddress s (i+1)) := by
    apply read_word_unchanged
    intro j hj
    change ((eventMemory s 3).writeN (s.regs.rsp - 192) (s.rip + 81) 8).read
      (spillAddress s (i+1) + BitVec.ofNat 64 j) = _
    apply writeN_outside
    intro q hq
    exact slots_separate e.stackRoom (x := i+1) (y := 24)
      (by omega) (by decide) (by omega) (by decide) (by omega) hj hq
  exact first.trans (second.trans (event_saved e 3 (by decide) i used))

theorem event_word_saved {g : Grants} {table socket action s v}
    (e : Entry g table socket action s) (saved : Saved s v) (value : Val) :
    Saved s {v with mem := v.mem.writeSize .q (s.regs.rdx + 16) value} := by
  intro i used
  apply Eq.trans _ (saved i used)
  apply read_word_unchanged
  intro j hj
  have stack := spill_span e (n := i+1) (i := j) (by omega) (by omega) hj
  apply writeN_outside
  intro k hk same
  have event : (eventRegion s).Contains (s.regs.rdx + 16#64 + BitVec.ofNat 64 k) :=
    shift_span (r := eventRegion s) (e.regionsValid _ (by simp)) (width := 8) (by change 16 + 8 ≤ 24; decide) k hk
  exact e.outputApart _ stack (same ▸ event)

end Discv5.ShellSend.X86_64.Linux
