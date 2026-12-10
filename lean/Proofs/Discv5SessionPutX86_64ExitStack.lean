import Proofs.Discv5SessionPutX86_64FindParentStack
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem exit_prefix_stack {base stop origin : Address} {s u : Cpu} {events : List Access}
    (cursor : Cursor base (50 : Site) s) (away : ∀ site : Site, sitePC base site ≠ stop)
    (lower : 128 ≤ origin.toNat) (sp : s.regs.rsp = origin - 56#64)
    (segment : Replay base stop s events u) (short : events.length ≤ 8) :
    origin.toNat - 128 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ origin.toNat := by
  let a : Cpu := {s with regs := s.regs.set .rax s.regs.r14, rip := sitePC base (51 : Site)}
  have h0 := move_at (j := 51) cursor (by rw [cursor.here]; exact away 50)
    .rax .r14 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s _ a ∧ Cursor base 51 a at h0
  obtain ⟨b, both, cb, bEq, _, bsp, _⟩ := return_prepare_public cursor away
  let t1 := popState base 53 .r15 b
  have h1 := pop_at (j := 53) cb (by rw [cb.here]; exact away 52) .r15 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop b _ t1 ∧ Cursor base 53 t1 at h1
  let t2 := popState base 54 .r14 t1
  have h2 := pop_at (j := 54) h1.2 (by rw [h1.2.here]; exact away 53) .r14 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t1 _ t2 ∧ Cursor base 54 t2 at h2
  let t3 := popState base 55 .r13 t2
  have h3 := pop_at (j := 55) h2.2 (by rw [h2.2.here]; exact away 54) .r13 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t2 _ t3 ∧ Cursor base 55 t3 at h3
  let t4 := popState base 56 .r12 t3
  have h4 := pop_at (j := 56) h3.2 (by rw [h3.2.here]; exact away 55) .r12 2 (by decide +kernel) (by decide +kernel)
  change Replay base stop t3 _ t4 ∧ Cursor base 56 t4 at h4
  let t5 := popState base 57 .rbp t4
  have h5 := pop_at (j := 57) h4.2 (by rw [h4.2.here]; exact away 56) .rbp 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t4 _ t5 ∧ Cursor base 57 t5 at h5
  let t6 := popState base 58 .rbx t5
  have h6 := pop_at (j := 58) h5.2 (by rw [h5.2.here]; exact away 57) .rbx 1 (by decide +kernel) (by decide +kernel)
  change Replay base stop t5 _ t6 ∧ Cursor base 58 t6 at h6
  have p1 := h0.1
  have p2 := both
  have p3 := p2.append h1.1
  have p4 := p3.append h2.1
  have p5 := p4.append h3.1
  have p6 := p5.append h4.1
  have p7 := p6.append h5.1
  have p8 := p7.append h6.1
  have enough : (56#64).toNat ≤ origin.toNat := by change 56 ≤ origin.toNat; omega
  have spNat : s.regs.rsp.toNat = origin.toNat - 56 := by rw [sp, BitVec.toNat_sub_of_le enough]; rfl
  have max := origin.isLt
  have size : events.length = 0 ∨ events.length = 1 ∨ events.length = 2 ∨ events.length = 3 ∨ events.length = 4 ∨
      events.length = 5 ∨ events.length = 6 ∨ events.length = 7 ∨ events.length = 8 := by omega
  rcases size with n | n | n | n | n | n | n | n | n
  · have eq := (segment.same_length (.done s) (by simpa using n)).1
    rw [eq, spNat]; omega
  · have eq := (segment.same_length p1 (by simp [n])).1
    rw [eq]; change origin.toNat - 128 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat ≤ origin.toNat
    rw [spNat]; omega
  · have eq := (segment.same_length p2 (by simp [n])).1
    rw [eq, bsp, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, show 8 % 2^64 = 8 by decide, spNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq := (segment.same_length p3 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 16 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
  · have eq := (segment.same_length p4 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 24 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
  · have eq := (segment.same_length p5 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 32 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
  · have eq := (segment.same_length p6 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 40 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
  · have eq := (segment.same_length p7 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 48 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
  · have eq := (segment.same_length p8 (by simp [n])).1
    rw [eq]
    simp only [t6,t5,t4,t3,t2,t1,popState,Regs.set,BitVec.add_assoc,bsp]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spNat]
    have bound : origin.toNat - 56 + 56 < 2^64 := by omega
    simp only [show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt bound]
    omega
end Discv5.SessionPut.X86_64
