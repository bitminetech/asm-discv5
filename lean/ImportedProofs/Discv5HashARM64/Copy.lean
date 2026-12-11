import ImportedProofs.Discv5HashARM64.Stack
import Equal.Discv5CopyARM64

namespace Discv5.Hash.ARM64

open Arm64
open Discv5.Copy.ARM64 (readBytes readBytes_length)

theorem nth_readBytes (mem : Memory) (p : Address) (n i : Nat) (fit : i < n) :
    (readBytes mem p n)[i]'(by rw [readBytes_length]; exact fit) = mem.read8 (p + BitVec.ofNat 64 i) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (mem.read8 p :: readBytes mem (p + 1#64) n)[i + 1]'_ = _
      rw [List.getElem_cons_succ, ih (p + 1#64) i (by omega)]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
      congr 1
      ac_rfl

theorem copied_byte {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t events)
    (i : Nat) (fit : i < Discv5.Copy.ARM64.size s) :
    t.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) := by
  have correct := (_root_.ARM64.discv5_copy.equal.reference s t events entry done).2
  rw [Discv5.Copy.reference] at correct
  have byte := congrArg (fun data : List (BitVec 8) => data[i]!) correct
  change (readBytes t.mem _ _)[i]! = (readBytes s.mem _ _)[i]! at byte
  rw [getElem!_pos _ _ (by rw [readBytes_length]; exact fit),
    getElem!_pos _ _ (by rw [readBytes_length]; exact fit)] at byte
  simpa only [nth_readBytes _ _ _ _ fit] using byte

theorem copy_child {s : State} (entry : Discv5.Copy.ARM64.Entry s) :
    ∃ t events, Discv5.Copy.ARM64.Completed s t events ∧
      StepsUntil (Discv5.Copy.ARM64.program s.pc)
        (fun current => current.pc = Discv5.Copy.ARM64.continuation s) s t ∧
      events.length ≤ 5 * Discv5.Copy.ARM64.size s + 4 ∧
      Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s ∧
      (∀ event ∈ events, Discv5.Copy.ARM64.Granted s event) ∧
      (∀ i < Discv5.Copy.ARM64.size s, t.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i) =
        s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i)) ∧
      (∀ a, ¬Discv5.Copy.ARM64.Within (s.readReg64 .x0) (Discv5.Copy.ARM64.size s) a →
        t.mem.cells a = s.mem.cells a) := by
  obtain ⟨t, events, done, native, _, bounded, _⟩ := _root_.ARM64.discv5_copy.equal.termination s entry
  have safety := _root_.ARM64.discv5_copy.equal.memorySafety s t events entry done
  exact ⟨t, events, done, native, bounded, (_root_.ARM64.discv5_copy.equal.abi s t events entry done).2,
    safety.1, copied_byte entry done, safety.2.1⟩

end Discv5.Hash.ARM64
