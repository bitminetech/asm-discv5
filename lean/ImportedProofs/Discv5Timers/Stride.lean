import ImportedProofs.Discv5Timers.Schedule

namespace Discv5.Timers

def entryAt (table : Word) (stride j : Nat) : Word :=
  table + BitVec.ofNat 64 (stride*j)

def remaining (limit j : Nat) := BitVec.ofNat 64 (limit-j)

theorem entry_step (base : Word) (size j : Nat) :
    entryAt base size j + BitVec.ofNat 64 size = entryAt base size (j+1) := by
  unfold entryAt
  rw [Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem remaining_step {j limit : Nat} (lt : j < limit) :
    remaining limit j - 1#64 = remaining limit (j+1) := by
  rw [BitVec.sub_eq_iff_eq_add]
  unfold remaining
  have h : limit - j = limit - (j+1) + 1 := by omega
  rw [h,BitVec.ofNat_add]

theorem remaining_live {j limit : Nat} (lt : j < limit) (bound : limit < 2^64) :
    remaining limit j ≠ 0 := by
  exact mt (counter_eq (n := limit-j) (k := 0) (by omega) (by decide)).mp (by omega)

end Discv5.Timers
