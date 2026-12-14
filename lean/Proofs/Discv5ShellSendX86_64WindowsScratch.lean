import Proofs.Discv5ShellSendX86_64WindowsNativeFrame
import Proofs.Discv5ShellNowX86_64WindowsMemory

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged spillAddress writeN_outside)
open Discv5.ShellSockaddr.X86_64 (shift_span)

/-- The native return address, home area and two outgoing arguments. -/
def scratch (s : Cpu) : Region := ⟨s.regs.rsp - 240, 56⟩

def Unchanged (s u v : Cpu) : Prop :=
  ∀ a, ¬(scratch s).Contains a → v.mem.read a = u.mem.read a

theorem Unchanged.trans {s u v w : Cpu} (first : Unchanged s u v) (second : Unchanged s v w) :
    Unchanged s u w := fun a h => (second a h).trans (first a h)

theorem scratch_byte {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    {n i : Nat} (fit : n + i < 56) :
    (scratch s).Contains (s.regs.rsp - 240 + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  have room := entry.stackRoom
  have valid : (scratch s).Valid := by
    change (s.regs.rsp - 240#64).toNat + 56 ≤ 2^64
    rw [BitVec.toNat_sub_of_le room]
    have := s.regs.rsp.isLt
    change s.regs.rsp.toNat - 240 + 56 ≤ 2^64
    omega
  exact shift_span valid (width := i+1) (by change n + (i+1) ≤ 56; omega) i (by omega)

theorem Unchanged.preserved {api g table socket act s u v}
    (h : Unchanged s u v) (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s u) (saved : Linux.Saved s u) (event : Linux.encodeEvent s u {}) :
    Frame api s v ∧ Linux.Saved s v ∧ Linux.encodeEvent s v {} := by
  have subset (a : Val) (inside : (scratch s).Contains a) : (frame s.regs.rsp).Contains a := by
    exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 56 ≤ 240) _)⟩
  refine ⟨fun a out => (h a (fun p => out (.inl (subset a p)))).trans (stable a out), ?_, ?_⟩
  · intro i hi
    refine Eq.trans ?_ (saved i hi)
    apply read_word_unchanged
    intro j hj
    apply h
    intro inside
    have room := entry.stackRoom
    have bound := inside.2
    change (s.regs.rsp - BitVec.ofNat 64 (8*(i+1)) + BitVec.ofNat 64 j).toNat <
      (s.regs.rsp - 240#64).toNat + 56 at bound
    rw [stack_byte_nat room (by omega) (by omega), BitVec.toNat_sub_of_le room,
      show (240#64).toNat = 240 from rfl] at bound
    omega
  · have same (off : Nat) (fit : off + 8 ≤ 24) :
        v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) =
        u.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) := by
      apply read_word_unchanged
      intro i hi
      apply h
      intro inside
      exact stack_separate_event entry _ (subset _ inside)
        (shift_span (r := Linux.eventRegion s) (entry.dataValid _ (by simp [writableRegions])) fit i hi)
    have size := same 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    exact ⟨size.trans event.1, (same 8 (by decide)).trans event.2.1, (same 16 (by decide)).trans event.2.2⟩

theorem Unchanged.destination {api g table socket act s u v}
    (h : Unchanged s u v) (entry : ScopedEntry api g table socket act s) (i : Nat) (fit : i < 32) :
    v.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
      u.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) := by
  apply h
  intro inside
  have room := entry.stackRoom
  have bound := inside.2
  rw [destination_address] at bound
  change (s.regs.rsp - BitVec.ofNat 64 184 + BitVec.ofNat 64 i).toNat <
    (s.regs.rsp - 240#64).toNat + 56 at bound
  rw [stack_byte_nat room (by omega) (by omega), BitVec.toNat_sub_of_le room,
    show (240#64).toNat = 240 from rfl] at bound
  omega

theorem transfer_unchanged {api g table socket act s u} (entry : ScopedEntry api g table socket act s)
    (sp : u.regs.rsp = localSP s) (name : Import) :
    Unchanged s u (transfer u s.rip api name) := by
  intro a outside
  change (u.mem.writeN (u.regs.rsp - 8) (returnPC s.rip name) 8).read a = _
  rw [sp, localSP, BitVec.sub_sub]
  apply writeN_outside
  intro i hi equal
  apply outside
  rw [equal]
  simpa only [BitVec.add_zero] using scratch_byte entry (n := 0) (i := i) (by omega)

theorem home_unchanged {api g table socket act s u} (entry : ScopedEntry api g table socket act s)
    (sp : u.regs.rsp = s.regs.rsp - 240) (v : Volatile) (value : BitVec 32) :
    Unchanged s u (nativeReturn v value u) := by
  intro a outside
  apply Discv5.ShellNow.X86_64.Windows.homeWrites_frame
  intro j equal
  apply outside
  rw [equal, sp]
  exact scratch_byte entry (n := 8) (i := j.val) (by have := j.isLt; omega)

theorem setup_unchanged {api g table socket act s u} (entry : ScopedEntry api g table socket act s)
    (p : Prepared api s u) : Unchanged s u (argumentSetup u) := by
  have mem := (argumentSetup_effect u p.live).2.2.2.2.2.2.1
  intro a outside
  rw [mem, p.stack, localSP]
  have off (n : Nat) (fit : n ≤ 40) (m : Mem) (v : Val) :
      (m.writeSize .q (s.regs.rsp - 232 + BitVec.ofNat 64 n) v).read a = m.read a := by
    apply writeN_outside
    intro i hi same
    apply outside
    rw [same]
    have base : s.regs.rsp - 232 = s.regs.rsp - 240 + 8 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [base, BitVec.add_assoc (s.regs.rsp - 240) 8 (BitVec.ofNat 64 n),
      show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact scratch_byte entry (n := 8+n) (i := i) (by change i < 8 at hi; omega)
  exact (off 32 (by decide) (u.mem.writeSize .q (s.regs.rsp - 232 + 40) u.regs.rax)
    (s.regs.rsp - 232 + 48)).trans (off 40 (by decide) u.mem u.regs.rax)

end Discv5.ShellSend.X86_64.Windows
