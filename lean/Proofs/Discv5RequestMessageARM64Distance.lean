import Proofs.Discv5RequestMessageARM64Dispatch
import Proofs.Discv5RequestMessageEthLib
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def distanceAddress (s : State) (index : Nat) : Address :=
  request s + BitVec.ofNat 64 (140 + 2 * index)

def distanceWord (s : State) (index : Nat) : BitVec 16 := s.mem.read16 (distanceAddress s index)

def encodedDistances (s : State) (n : Nat) : List (BitVec 8) :=
  distanceBody ((distances s).take n)

def distanceStart (s : State) : Address := source s + 10#64

structure LoopCursor (s t : State) (j : Site) (n : Nat) : Prop where
  cursor : Cursor s j t
  scratchReg : t.readReg64 (.gpr 28) = scratch s
  requestReg : t.readReg64 (.gpr 19) = request s
  headerPtr : t.readReg64 (.gpr 21) = requestPrefixEnd s
  nextPtr : t.readReg64 (.gpr 20) = source s + BitVec.ofNat 64 (10 + (encodedDistances s n).length)
  counter : t.readReg64 (.gpr 22) = BitVec.ofNat 64 n
  contents : t.mem = (afterStoreMemory s).writeBytes (distanceStart s) (encodedDistances s n)

theorem distance_list_len (s : State) : (distances s).length = distanceCount s := by
  simp [distances]

theorem distance_list_index (s : State) (n : Nat) (valid : n < distanceCount s) :
    (distances s)[n]'(by rw [distance_list_len]; exact valid) = distanceWord s n := by
  simp [distances, distanceWord, distanceAddress]

private theorem take_after {α : Type} (xs : List α) (n : Nat) (fit : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons head tail => rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons head tail =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (List.cons head) (ih tail (by simpa using fit))

theorem append_distance (s : State) (n : Nat) (valid : n < distanceCount s) :
    encodedDistances s (n + 1) = encodedDistances s n ++ uintBytes ((distanceWord s n).zeroExtend 64) := by
  unfold encodedDistances distanceBody
  rw [take_after _ _ (by rw [distance_list_len]; exact valid), List.flatMap_append]
  simp [distance_list_index s n valid, uintBytes]

theorem distance_bound (s : State) (n : Nat) : (encodedDistances s n).length ≤ 9 * n := by
  have bound := distance_payload_bound ((distances s).take n)
  have cut : ((distances s).take n).length ≤ n := by rw [List.length_take]; exact Nat.min_le_left _ _
  unfold encodedDistances
  omega

theorem prepare_loop {s t : State} (entry : Entry s) (before : Dispatch s t 28) :
    ∃ u, Replay s.pc (returnPC s) t [plain s.pc 28, plain s.pc 29, plain s.pc 30] u ∧ LoopCursor s u 31 0 := by
  obtain ⟨h28, c29⟩ := before.cursor.moveAt (j := 29) entry 21 20 (by decide) (by decide) rfl rfl
  obtain ⟨h29, c30⟩ := c29.addAt (j := 30) entry 20 20 1 (by decide) (by decide) rfl rfl
  obtain ⟨h30, c31⟩ := c30.constantAt (j := 31) entry 22 0 (by decide) (by decide) rfl rfl
  let t29 := writeAt t 21 (t.readReg64 (.gpr 20)) (sitePC s.pc 29)
  let t30 := writeAt t29 20 (t29.readReg64 (.gpr 20) + 1#64) (sitePC s.pc 30)
  let t31 := writeAt t30 22 0 (sitePC s.pc 31)
  have mem : t31.mem = (afterStoreMemory s).writeBytes (distanceStart s) (encodedDistances s 0) := by
    change t.mem = _
    simp only [encodedDistances, List.take_zero, distanceBody, List.flatMap_nil, Memory.writeBytes]
    exact before.contents
  refine ⟨t31, h28.append (h29.append h30), ⟨c31, ?_, ?_, ?_, ?_, write_same _ 22 _ _ (by decide), mem⟩⟩
  · exact (write_other _ 22 28 _ _ (by decide)).trans
      ((write_other _ 20 28 _ _ (by decide)).trans ((write_other _ 21 28 _ _ (by decide)).trans before.scratchReg))
  · exact (write_other _ 22 19 _ _ (by decide)).trans
      ((write_other _ 20 19 _ _ (by decide)).trans ((write_other _ 21 19 _ _ (by decide)).trans before.requestReg))
  · exact (write_other _ 22 21 _ _ (by decide)).trans
      ((write_other _ 20 21 _ _ (by decide)).trans ((write_same _ 21 _ _ (by decide)).trans before.ptr))
  · have first : requestPrefixEnd s + 1#64 = source s + 10#64 := by
      unfold requestPrefixEnd
      rw [BitVec.add_assoc]
      rfl
    exact (write_other _ 22 20 _ _ (by decide)).trans ((write_same _ 20 _ _ (by decide)).trans
      (show (writeAt t 21 (t.readReg64 (.gpr 20)) (sitePC s.pc 29)).readReg64 (.gpr 20) + 1#64 =
          source s + 10#64 from by rw [write_other _ 21 20 _ _ (by decide), before.ptr, first]))

def compareCount (t : State) : State :=
  (t.setPState (AddWithCarry64 (t.readReg64 (.gpr 22)) (~~~t.readReg64 (.gpr 9)) true).2).advancePC

private theorem carry_small (a b : Fin 4) :
    (AddWithCarry64 (BitVec.ofNat 64 a.val) (~~~BitVec.ofNat 64 b.val) true).2.c =
      decide (b.val ≤ a.val) := by decide +revert +kernel

theorem guard_loop {s t : State} (entry : Entry s) (n : Nat) (bound : distanceCount s ≤ 3)
    (valid : n ≤ distanceCount s) (before : LoopCursor s t 31 n) :
    ∃ u, Replay s.pc (returnPC s) t [readEvent s.pc 31 (request s + 136#64) 1, plain s.pc 32, plain s.pc 33] u ∧
      (if n < distanceCount s then LoopCursor s u 34 n else LoopCursor s u 41 n) := by
  obtain ⟨read, c32⟩ := before.cursor.loadByte (j := 32) entry 9 19 (requestLoan s) 136
    (by simp [readRegions]) (show 137 ≤ 146 from by decide) before.requestReg (by decide) (by decide) rfl rfl
  let t32 := writeAt t 9 ((s.mem.read8 ((requestLoan s).base + 136#64)).zeroExtend 64) (sitePC s.pc 32)
  have c32' : Cursor s 32 t32 := c32
  let t33 := compareCount t32
  have at33 : t33.pc = sitePC s.pc 33 := site_add _ 32 33 4#64 rfl
  have compare : Replay s.pc (returnPC s) t32 [plain s.pc 32] t33 :=
    c32'.instruction entry (by
      change (program s.pc).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0) t32 = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, t33, compareCount, State.readReg, shiftVal, shift64,
        State.writeReg, State.writeReg64, State.setPState, State.advancePC]) (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) c32'.pc)
  have c33 : Cursor s 33 t33 :=
    ⟨at33, c32'.live, c32'.mem, c32'.sp, c32'.frame.trans (core_flags _ _ _)⟩
  have carry : t33.pstate.c = decide (distanceCount s ≤ n) := by
    change (AddWithCarry64 (t32.readReg64 (.gpr 22)) (~~~t32.readReg64 (.gpr 9)) true).2.c = _
    have idx : t32.readReg64 (.gpr 22) = BitVec.ofNat 64 n :=
      (show t32.readReg64 (.gpr 22) = t.readReg64 (.gpr 22) from write_other _ 9 22 _ _ (by decide)).trans before.counter
    have limit : t32.readReg64 (.gpr 9) = BitVec.ofNat 64 (distanceCount s) := by
      unfold t32
      rw [write_same _ 9 _ _ (by decide)]
      apply BitVec.eq_of_toNat_eq
      change ((s.mem.read8 (request s + 136#64)).setWidth 64).toNat = (BitVec.ofNat 64 (distanceCount s)).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rfl
    rw [idx, limit]
    exact carry_small ⟨n, by omega⟩ ⟨distanceCount s, by omega⟩
  have keep (j : Site) (c : Cursor s j (t33.setPC (sitePC s.pc j))) :
      LoopCursor s (t33.setPC (sitePC s.pc j)) j n := by
    refine ⟨c, ?_, ?_, ?_, ?_, ?_, before.contents⟩
    · exact (show t32.readReg64 (.gpr 28) = t.readReg64 (.gpr 28) from write_other _ 9 28 _ _ (by decide)).trans before.scratchReg
    · exact (show t32.readReg64 (.gpr 19) = t.readReg64 (.gpr 19) from write_other _ 9 19 _ _ (by decide)).trans before.requestReg
    · exact (show t32.readReg64 (.gpr 21) = t.readReg64 (.gpr 21) from write_other _ 9 21 _ _ (by decide)).trans before.headerPtr
    · exact (show t32.readReg64 (.gpr 20) = t.readReg64 (.gpr 20) from write_other _ 9 20 _ _ (by decide)).trans before.nextPtr
    · exact (show t32.readReg64 (.gpr 22) = t.readReg64 (.gpr 22) from write_other _ 9 22 _ _ (by decide)).trans before.counter
  by_cases more : n < distanceCount s
  · have no := decide_eq_false (show ¬ distanceCount s ≤ n by omega)
    obtain ⟨branch, next⟩ := c33.jump (j := 34) entry (by
      change (if t33.pstate.c then t33.setPC (t33.pc + 32#64) else t33.advancePC) = _
      rw [carry, no]
      change t33.setPC (t33.pc + 4#64) = _
      rw [at33, site_add _ 33 34 4#64 rfl])
      (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) at33)
    exact ⟨_, read.append (compare.append branch), by rw [if_pos more]; exact keep 34 next⟩
  · have yes := decide_eq_true (show distanceCount s ≤ n by omega)
    obtain ⟨branch, next⟩ := c33.jump (j := 41) entry (by
      change (if t33.pstate.c then t33.setPC (t33.pc + 32#64) else t33.advancePC) = _
      rw [carry, yes]
      change t33.setPC (t33.pc + 32#64) = _
      rw [at33, site_add _ 33 41 32#64 rfl])
      (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) at33)
    exact ⟨_, read.append (compare.append branch), by rw [if_neg more]; exact keep 41 next⟩

private theorem half_opcode (s : State) (grant : s.mem.canRead (s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 22) <<< 1)) 2 = true) :
    execInstWithSvc noSyscalls (.ldr .W32 .H16 false (.gpr 1) (.RegOffset (.gpr 9) (.gpr 22) .UXTX 1)) s =
      writeAt s 1 ((s.mem.read16 (s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 22) <<< 1))).zeroExtend 64) (s.pc + 4#64) := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 22) <<< 1)) 2) then _ else _) = _
  rw [grant]
  simp [evalAddrMode, Memory.readSized, State.writeReg, State.writeReg64, State.advancePC,
    State.setPC, writeAt, extendVal]

theorem load_distance {s t : State} (entry : Entry s) (n : Nat) (inside : n < distanceCount s)
    (cap : distanceCount s ≤ 3) (before : LoopCursor s t 34 n) :
    ∃ u, Replay s.pc (returnPC s) t [plain s.pc 34, readEvent s.pc 35 (distanceAddress s n) 2, plain s.pc 36] u ∧
      LoopCursor s u 37 n ∧ u.readReg64 .x0 = source s + BitVec.ofNat 64 (10 + (encodedDistances s n).length) ∧
      u.readReg64 .x1 = (distanceWord s n).zeroExtend 64 := by
  obtain ⟨addBase, c35⟩ := before.cursor.addAt (j := 35) entry 9 19 140 (by decide) (by decide) rfl rfl
  let t35 := writeAt t 9 (t.readReg64 (.gpr 19) + 140#64) (sitePC s.pc 35)
  have c35' : Cursor s 35 t35 := c35
  have addr : t35.readReg64 (.gpr 9) + (t35.readReg64 (.gpr 22) <<< 1) = distanceAddress s n := by
    change (writeAt t 9 _ _).readReg64 (.gpr 9) + ((writeAt t 9 _ _).readReg64 (.gpr 22) <<< 1) = _
    rw [write_same _ 9 _ _ (by decide), write_other _ 9 22 _ _ (by decide), before.counter]
    have base : t.readReg64 (.gpr 19) = request s := before.requestReg
    have shift : (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
      have small : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases small with rfl | rfl | rfl <;> rfl
    rw [base, distanceAddress, BitVec.add_assoc, shift, show 140#64 = BitVec.ofNat 64 140 from rfl,
      ← BitVec.ofNat_add]
  have enough : 140 + 2 * n + 2 ≤ (requestLoan s).size := by
    change 140 + 2 * n + 2 ≤ 146
    omega
  have word : t35.mem.read16 (distanceAddress s n) = distanceWord s n :=
    half_agrees (loan_byte entry c35'.mem (requestLoan s) (by simp [readRegions]) _ 2 enough)
  have grant : t35.mem.canRead (distanceAddress s n) 2 = true :=
    c35'.mem.read _ _ (read_subrange _ _ _ _ _ entry.requestRead enough)
  have eff : (program s.pc).evalInst instructions[35]! t35 =
      writeAt t35 1 ((distanceWord s n).zeroExtend 64) (sitePC s.pc 36) := by
    change execInstWithSvc noSyscalls (.ldr .W32 .H16 false (.gpr 1) (.RegOffset (.gpr 9) (.gpr 22) .UXTX 1)) t35 = _
    rw [half_opcode _ (addr.symm ▸ grant), addr, word, c35'.pc, site_add _ 35 36 _ rfl]
  have trace : observe t35 instructions[35]! = readEvent s.pc 35 (distanceAddress s n) 2 := by
    change (⟨t35.pc, some (t35.readReg64 (.gpr 9) + (t35.readReg64 (.gpr 22) <<< 1), 2), none⟩ : Access) = _
    rw [addr, c35'.pc]
    rfl
  obtain ⟨read, c36⟩ := c35'.write (j := 36) entry 1 _ (by decide) eff trace
  obtain ⟨move, c37⟩ := c36.moveAt (j := 37) entry 0 20 (by decide) (by decide) rfl rfl
  have same (r : BitVec 5) (h9 : r ≠ 9#5) (h1 : r ≠ 1#5) (h0 : r ≠ 0#5) :
      (writeAt (writeAt t35 1 ((distanceWord s n).zeroExtend 64) (sitePC s.pc 36))
        0 ((writeAt t35 1 ((distanceWord s n).zeroExtend 64) (sitePC s.pc 36)).readReg64 (.gpr 20))
        (sitePC s.pc 37)).readReg64 (.gpr r) = t.readReg64 (.gpr r) :=
    (write_other _ 0 r _ _ h0).trans ((write_other _ 1 r _ _ h1).trans (write_other _ 9 r _ _ h9))
  refine ⟨_, addBase.append (read.append move), ⟨c37, ?_, ?_, ?_, ?_, ?_, before.contents⟩, ?_, ?_⟩
  · exact (same 28 (by decide) (by decide) (by decide)).trans before.scratchReg
  · exact (same 19 (by decide) (by decide) (by decide)).trans before.requestReg
  · exact (same 21 (by decide) (by decide) (by decide)).trans before.headerPtr
  · exact (same 20 (by decide) (by decide) (by decide)).trans before.nextPtr
  · exact (same 22 (by decide) (by decide) (by decide)).trans before.counter
  · exact (write_same _ 0 _ _ (by decide)).trans
      ((write_other _ 1 20 _ _ (by decide)).trans ((write_other _ 9 20 _ _ (by decide)).trans before.nextPtr))
  · exact (write_other _ 0 1 _ _ (by decide)).trans (write_same _ 1 _ _ (by decide))

end Discv5.RequestMessage.ARM64
