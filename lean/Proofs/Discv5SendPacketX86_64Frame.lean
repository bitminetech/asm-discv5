import Proofs.Discv5SendPacketX86_64Rollback

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress writeN_outside read_word_unchanged)

theorem preserve_frame {g : Grants} {actual : Nat} {s v w : Cpu} {resume : Address}
    (entry : Entry g actual s) (fits : Fits s)
    (inside : ∀ a, (Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a →
      (actionBytes s).Contains a)
    (before : AuthorityFrame s v.mem)
    (after : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a →
      w.mem.read a = (copyCall s v resume).mem.read a) :
    AuthorityFrame s w.mem := by
  intro a stack nested loan
  rw [keeps_call_byte a after (fun h => loan (action_in_loan entry fits a (inside a h)))
    (call_slot_outside entry stack)]
  exact before a stack nested loan

theorem preserve_saved {g : Grants} {actual : Nat} {s v w : Cpu} {resume : Address}
    (entry : Entry g actual s) (fits : Fits s)
    (inside : ∀ a, (Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a →
      (actionBytes s).Contains a)
    (before : Saved s v.mem)
    (after : ∀ a, ¬(Discv5.Copy.X86_64.destination (copyCall s v resume)).Contains a →
      w.mem.read a = (copyCall s v resume).mem.read a) :
    Saved s w.mem := by
  intro i hi
  apply Eq.trans _ (before i hi)
  apply read_word_unchanged
  intro j hj
  have owned := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hj
  apply keeps_call_byte _ after
  · intro h
    exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 _
      (action_in_loan entry fits _ (inside _ h)) owned
  · intro k hk eq
    exact separate_spills entry (by omega : i + 1 ≤ 8) (by decide : 8 ≤ 8) (by omega) j hj k hk eq.symm

theorem length_store_span {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base) :
    Span (actionBytes s) (v.regs.r13 + 48#64) 8 := by
  rw [out]
  exact group_span (action_valid entry fits) (off := 48) (n := 8) (by
    change 48 + 8 ≤ length (packetLength s)
    have h := (packet_length_bounds (packetLength s)).1
    omega)

theorem length_store_keeps {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base)
    {a : Address} (outside : ¬(actionBytes s).Contains a) :
    (lengthStored s v).mem.read a = v.mem.read a := by
  change (v.mem.writeSize .q (v.regs.r13 + 48#64) v.regs.r12).read a = _
  apply writeN_outside
  intro j hj eq
  exact outside (eq ▸ length_store_span entry fits out j hj)

theorem length_store_saved {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (fits : Fits s) (out : v.regs.r13 = (actionBytes s).base) (before : Saved s v.mem) :
    Saved s (lengthStored s v).mem := by
  intro i hi
  apply Eq.trans _ (before i hi)
  apply read_word_unchanged
  intro j hj
  have owned := spill_span entry (show 0 < i + 1 by omega) (show i + 1 ≤ 8 by omega) j hj
  apply length_store_keeps entry fits out
  intro h
  exact (entry.stacksApart (Discv5.Action.X86_64.loan s) (by simp)).1 _
    (action_in_loan entry fits _ h) owned

end Discv5.SendPacket.X86_64
