import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBEPlan

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LoadBE.RISCV64 (observe roundTrace finishTrace loopTrace callTrace)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def loadBETrace (base : Addr) : CPU → List (Fin 10) → List Discv5.LoadBE.RISCV64.Access
  | _, [] => []
  | s, i :: rest =>
    let site := loadBESitePlan i
    observe (base + BitVec.ofNat 64 site.offset) site (s.reg 10#5) ::
      loadBETrace base ((loadBEInstruction i).step s) rest

private theorem load_be_trace_append (base : Addr) (s : CPU) (a b : List (Fin 10)) :
    loadBETrace base s (a ++ b) =
      loadBETrace base s a ++ loadBETrace base (loadBEEnding s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change _ :: loadBETrace base ((loadBEInstruction i).step s) (rest ++ b) =
      _ :: (loadBETrace base ((loadBEInstruction i).step s) rest ++
        loadBETrace base (loadBEEnding ((loadBEInstruction i).step s) rest) b)
    rw [ih]

private theorem load_be_round_trace (base : Addr) (s : CPU) :
    loadBETrace base s loadBEIteration = roundTrace base (s.reg 10#5) := by
  have pointer : ((loadBEInstruction 1).step s).reg 10#5 = s.reg 10#5 := by
    simp only [loadBEInstruction, loadBEOp, Instruction.step]
    split <;> rfl
  simp only [loadBEIteration, loadBETrace, roundTrace, Discv5.LoadBE.RISCV64.roundSites,
    List.map_cons, List.map_nil]
  rw [show ∀ x y : Addr, observe x (loadBESitePlan 2) y =
      ⟨x, Discv5.LoadBE.RISCV64.granulesAt x (loadBESitePlan 2).encoding, some y⟩ by intros; rfl,
    pointer]
  rfl

private theorem load_be_finish_trace (base : Addr) (s : CPU) :
    loadBETrace base s [1,8,9] = finishTrace base := rfl

private theorem load_be_rounds_trace {base : Addr} {s : CPU} {count : Nat}
    (pc : s.pc = base + 2#64) (remaining : s.reg 11#5 = BitVec.ofNat 64 count)
    (small : count ≤ 8)
    (reads : ∀ i < count, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true) :
    loadBETrace base s (loadBERounds count) = loopTrace base (s.reg 10#5) count := by
  induction count generalizing s with
  | zero => exact load_be_finish_trace base s
  | succ count ih =>
    have read : s.mem.canRead (s.reg 10#5) 1 = true := by simpa using reads 0 (by omega)
    obtain ⟨_, afterPC, afterPointer, nextCount, _, keptMemory⟩ :=
      load_be_round_shape pc remaining (by omega) read
    have restReads : ∀ i < count, (loadBERound s).mem.canRead
        ((loadBERound s).reg 10#5 + BitVec.ofNat 64 i) 1 = true := by
      intro i inside
      rw [afterPointer, keptMemory, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 by rfl,
        ← BitVec.ofNat_add]
      exact reads (1 + i) (by omega)
    rw [loadBERounds, load_be_trace_append, load_be_round_trace]
    change _ ++ loadBETrace base (loadBERound s) (loadBERounds count) =
      _ ++ loopTrace base (s.reg 10#5 + 1#64) count
    rw [ih afterPC nextCount (by omega) restReads, afterPointer]

theorem load_be_plan_trace_for {n : Nat} {s : CPU} {base : Addr}
    (small : n ≤ 8) (pc : s.pc = base) (count : s.reg 11#5 = BitVec.ofNat 64 n)
    (reads : ∀ i < n, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true) :
    loadBETrace base s (loadBEFor n) = callTrace base (s.reg 10#5) n := by
  let start := (loadBEInstruction 0).step s
  have after : start.pc = base + 2#64 := by change s.pc + 2#64 = _; rw [pc]
  have value : start.reg 11#5 = BitVec.ofNat 64 n := by
    simpa (config := {decide := true}) [start, loadBEInstruction, loadBEOp, Instruction.step,
      reg_put, reg_advance] using count
  have pointer : start.reg 10#5 = s.reg 10#5 := by
    simp (config := {decide := true}) [start, loadBEInstruction, loadBEOp, Instruction.step,
      reg_put, reg_advance]
  have plan : (loadBEFor n) = 0 :: loadBERounds n := rfl
  rw [plan, loadBETrace, callTrace,
    load_be_rounds_trace after value small (by simpa only [pointer] using reads), pointer]
  change observe (base + 0#64) _ _ :: _ = _
  rw [BitVec.add_zero]
  rfl

theorem load_be_plan_trace {s : CPU} {base : Addr}
    (pc : s.pc = base) (count : s.reg 11#5 = 8#64)
    (reads : ∀ i < 8, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true) :
    loadBETrace base s loadBEPlan = callTrace base (s.reg 10#5) 8 :=
  load_be_plan_trace_for (n := 8) (by decide) pc count reads

end Discv5.PacketDecode.RISCV64
