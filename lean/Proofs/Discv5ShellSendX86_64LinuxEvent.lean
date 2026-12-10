import Proofs.Discv5ShellSendX86_64LinuxReply

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (read_word_unchanged read_write_word writeN_outside)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem event_offsets_apart {s : Cpu} {n m i j : Nat}
    (nValid : n < 3) (mValid : m < 3) (diff : n ≠ m) (iFit : i < 8) (jFit : j < 8) :
    s.regs.rdx + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 i ≠
      s.regs.rdx + BitVec.ofNat 64 (8*m) + BitVec.ofNat 64 j := by
  intro eq
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  have off := congrArg BitVec.toNat ((BitVec.add_right_inj s.regs.rdx).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8*n+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8*m+j < 2^64 by omega)] at off
  omega

theorem event_word {s : Cpu}
    (n : Nat) (fit : n ≤ 3) {i : Nat} (used : i < n) :
    (eventMemory s n).readSize .q (s.regs.rdx + BitVec.ofNat 64 (8*i)) = eventWord i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold eventMemory
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · calc
        _ = (eventMemory s n).readSize .q (s.regs.rdx + BitVec.ofNat 64 (8*i)) := by
          apply read_word_unchanged
          intro j hj
          exact writeN_outside _ _ _ _ _ (fun q hq =>
            event_offsets_apart (by omega) (by omega) newest hj hq)
        _ = _ := ih (by omega) (by omega)

theorem event_initialized (s : Cpu) :
    encodeEvent s (startingBranch s) {} := by
  have size := event_word (s := s) 3 (by decide) (i := 0) (by decide)
  have kind := event_word (s := s) 3 (by decide) (i := 1) (by decide)
  have error := event_word (s := s) 3 (by decide) (i := 2) (by decide)
  refine ⟨?_, kind, error⟩
  simpa using size

theorem event_from_child {g : Grants} {table socket endpoint payload s v trace}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) trace v) : encodeEvent s v {} := by
  rw [← child_continuation] at run
  have childFrame := (X86_64.Linux.discv5_shell_sockaddr.equal.memorySafety g (childEntry s) v trace
    (sockaddr_checks e) run).2
  have outIn := (child_stack_extents e).2.2.2.1
  have valid := e.regionsValid (eventRegion s) (by simp)
  have same (off : Nat) (fit : off + 8 ≤ 24) :
      v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) =
        (startingBranch s).mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) := by
    apply read_word_unchanged
    intro i hi
    have event : (eventRegion s).Contains (s.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      shift_span valid fit i hi
    have notStack : ¬(frame s.regs.rsp).Contains (s.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      fun inStack => e.outputApart _ inStack event
    rw [childFrame _ (fun inside => notStack (outIn _ inside))]
    change ((startingBranch s).mem.writeN (s.regs.rsp - 192) (s.rip + 81) 8).read
      (s.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = _
    apply writeN_outside
    intro j hj equal
    apply notStack
    rw [equal]
    have inside := stack_span e (n := 192) (off := 0) (i := j) (by decide) (by omega)
    simpa only [BitVec.add_zero] using inside
  obtain ⟨size, kind, error⟩ := event_initialized s
  have sizeSame : v.mem.readSize .q s.regs.rdx = (startingBranch s).mem.readSize .q s.regs.rdx := by
    simpa using same 0 (by decide)
  exact ⟨sizeSame.trans size,
    (same 8 (by decide)).trans kind, (same 16 (by decide)).trans error⟩

theorem event_copy {s v t : Cpu} (event : SentEvent) (same : t.mem = v.mem)
    (encoded : encodeEvent s v event) : encodeEvent s t event := by
  unfold encodeEvent
  rw [same]
  exact encoded

end Discv5.ShellSend.X86_64.Linux
