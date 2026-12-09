import Models.Discv5ShellNowX86_64Windows

namespace Discv5.ShellNow.X86_64.Windows
open X86
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem decode_append (xs ys : List UInt8) (i : Instr) (h : decode xs = some i) :
    decode (xs ++ ys) = some i := by
  fun_cases decode xs <;> simp_all [decode]


theorem fetch_prefix (s : Cpu) {m n : Nat} (h : m ≤ n) :
    (fetch s n).take m = fetch s m := by
  unfold fetch
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem fetch_decode_unique (s : Cpu) (i j : Instr)
    (hi : decode (fetch s i.len) = some i)
    (hj : decode (fetch s j.len) = some j) : i = j := by
  rcases Nat.le_total i.len j.len with h | h
  · have parts := List.take_append_drop i.len (fetch s j.len)
    rw [fetch_prefix s h] at parts
    have other := decode_append (fetch s i.len) ((fetch s j.len).drop i.len) i hi
    rw [parts, hj] at other
    exact Option.some.inj other.symm
  · have parts := List.take_append_drop j.len (fetch s i.len)
    rw [fetch_prefix s h] at parts
    have other := decode_append (fetch s j.len) ((fetch s i.len).drop j.len) j hj
    rw [parts, hi] at other
    exact Option.some.inj other

end Discv5.ShellNow.X86_64.Windows
