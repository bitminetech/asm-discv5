import Proofs.X25519Invert.RISCV64PublicBoundary
import ImportedProofs.Secp256k1Verify.RISCV64.PointDecision
import ImportedProofs.Secp256k1Verify.RISCV64.HashStage
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.P256.ModPow.RISCV64 (Readable run read_limbs_of_agreement)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X25519.Invert.RISCV64 (Op observations scalar)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (words_value_injective)
open Crypto.P256.PointLoad.ARM64 (mask_zero)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private def stackReads (s : CPU) (off : Nat) : List Access :=
  [0,8,16,24].map fun j => .read (s.reg 2 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) .double

set_option linter.unusedSimpArgs false in
private theorem load_access (s : CPU) : dataEvents loadAffineX s = stackReads s 480 := by
  simp (config := {decide := true}) [loadAffineX, stackReads, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem compare_access (s : CPU) : dataEvents (comparePoint ++ [setResult]) s = stackReads s 544 := by
  simp (config := {decide := true}) [comparePoint, xorSlot, setResult, stackReads, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    BitVec.add_assoc]

private theorem Entry.stack_read_path {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (off : Nat) (fit : off + 32 ≤ 944) (aligned : off % 8 = 0)
    (sp : u.reg 2 = s.reg 2 - 944#64) (atOff : Nat)
    (pc : u.pc = s.pc + BitVec.ofNat 64 atOff) (ops : List Op)
    (access : dataEvents ops u = stackReads u off) (code : checkFragment (images s.pc) .verify atOff ops = true) :
    Replay (images s.pc) u (observations ops u) (run ops u) := by
  refine wrapper_replay code pc (past.keeps_code h.loaded) (past.keeps_exec (h.executable .verify)) (data_grants ?_)
  rw [access]
  intro e hit
  obtain ⟨j,member,rfl⟩ := List.mem_map.mp hit
  have options : j = 0 ∨ j = 8 ∨ j = 16 ∨ j = 24 := by simpa using member
  have bound : j ≤ 24 := by rcases options with rfl | rfl | rfl | rfl <;> decide
  have multiple : j % 8 = 0 := by rcases options with rfl | rfl | rfl | rfl <;> decide
  have address : u.reg 2 + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      (stack s).base + BitVec.ofNat 64 (992 + off + j) := by
    rw [sp]
    change s.reg 2 - 944#64 + _ + _ = (s.reg 2 - 1936#64) + _
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact (Readable.replay h.stackRead past).window (992+off+j) (by omega) (by change _ ≤ 1936; omega)

structure Decision (s u t : CPU) (expected : Bool) : Prop where
  pc : t.pc = s.pc + 0x70e#64
  stack : t.reg 2 = s.reg 2 - 944#64
  output : t.reg 20 = s.reg 13
  verdict : t.reg 21 = if expected then 1#64 else 0#64
  memory : t.mem = u.mem

private theorem load_code (base : Addr) : checkFragment (images base) .verify 0x652 loadAffineX = true := decision_sites.1
private theorem reduce_code (base : Addr) : checkFragment (images base) .verify 0x65a reduceOrder = true := reduction_sites.2
private theorem compare_code (base : Addr) : checkFragment (images base) .verify 0x6e0 (comparePoint ++ [setResult]) = true :=
  decision_sites.2

private theorem decision_count : loadAffineX.length + reduceOrder.length + (comparePoint ++ [setResult]).length ≤ 100 := by
  decide +kernel

attribute [local irreducible] loadAffineX comparePoint reduceOrder

def decisionTrace (u : CPU) :=
  observations ((loadAffineX ++ reduceOrder) ++ (comparePoint ++ [setResult])) u

theorem Entry.decide_point_observed {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + 0x652#64) (state : ScalarState s u)
    {r : Nat} {expected : Bool} (rAt : localWord s u 544 = r)
    (correct : decide (localWord s u 480 % order = r) = expected) :
    ∃ t, Replay (images s.pc) u (decisionTrace u) t ∧ Decision s u t expected ∧ (decisionTrace u).length ≤ 100 := by
  let v := run loadAffineX u
  let w := run reduceOrder v
  let x := run comparePoint w
  let t := setResult.step x
  have loaded := affine_x_effect u
  have vPC : v.pc = s.pc + 0x65a#64 := by rw [loaded.2.2.2.2.2,pc,BitVec.add_assoc]; rfl
  have vSP := loaded.2.2.1.trans state.stack
  have vOrder := loaded.2.2.2.2.1.trans state.orderPtr
  have modulus : (modulusWordsAt v).value = order := by
    let slot := regionSlice (linked s) 0x1820 32
    have room : 0x1820 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
    have equal := read_limbs_of_agreement s.mem u.mem slot (regionSlice_valid _ _ _ h.imageRead.extent room)
      (by change 32 ≤ 32; decide) (fun p hit => state.stable p (regionSlice_inside _ _ _ h.imageRead.extent room p hit))
    have form : modulusWordsAt v = readLimbs u.mem slot.base := by
      unfold modulusWordsAt readLimbs
      rw [vOrder,loaded.2.1]
      rfl
    rw [form,equal]
    exact curve.orderValue
  have load := h.stack_read_path past 480 (by decide) (by decide) state.stack 0x652 pc _ (load_access u) (load_code s.pc)
  have reduce := h.reduce_stage (past.append load) 0x65a vPC vOrder (reduce_code s.pc)
  have reduced := reduce_order_effect v modulus
  have wPC : w.pc = s.pc + 0x6e0#64 := by rw [reduced.pc,vPC,BitVec.add_assoc]; rfl
  have wSP := reduced.stack.trans vSP
  have wOut := reduced.output.trans (loaded.2.2.2.1.trans state.output)
  have wMem := reduced.mem.trans loaded.2.1
  have compare := h.stack_read_path ((past.append load).append reduce) 544 (by decide) (by decide)
    wSP 0x6e0 wPC _ (compare_access w) (compare_code s.pc)
  have eq := compare_point w
  have result := set_result x
  have decision : (x.reg 14 = 0#64) ↔ expected = true := by
    rw [← correct, decide_eq_true_eq, eq.mask, mask_zero, ← words_value_injective.eq_iff,
      reduced.value, loaded.1, wMem, wSP, state.stack, ← point_slot_base s 480 32, ← point_slot_base s 544 32]
    change (localWord s u 480 % order = localWord s u 544) ↔ _
    rw [rAt]
  have same : run (comparePoint ++ [setResult]) w = t := by
    rw [show run (comparePoint ++ [setResult]) w = run [setResult] (run comparePoint w) from List.foldl_append]
    rfl
  refine ⟨t,?_,⟨?_,result.2.2.1.trans (eq.stack.trans wSP),
    result.2.1.trans (eq.output.trans wOut),?_,result.2.2.2.1.trans (eq.memory.trans wMem)⟩,?_⟩
  · rw [decisionTrace, Crypto.X25519.Invert.RISCV64.observations_append,
      Crypto.X25519.Invert.RISCV64.observations_append]
    rw [show Crypto.X25519.Invert.RISCV64.execute (loadAffineX ++ reduceOrder) u = w
      from List.foldl_append]
    exact (load.append reduce).append (same ▸ compare)
  · rw [result.2.2.2.2,eq.pc,wPC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [result.1]
    by_cases b : expected = true
    · rw [if_pos (decision.mpr b),if_pos b]
    · rw [if_neg (fun hit => b (decision.mp hit)),if_neg b]
  · simp only [decisionTrace, observations_length]
    decide +kernel

theorem Entry.decide_point {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (curve : CurveConstants s) (past : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + 0x652#64) (state : ScalarState s u)
    {r : Nat} {expected : Bool} (rAt : localWord s u 544 = r)
    (correct : decide (localWord s u 480 % order = r) = expected) :
    ∃ t events, Replay (images s.pc) u events t ∧ Decision s u t expected ∧ events.length ≤ 100 := by
  obtain ⟨t, replay, decided, bound⟩ := h.decide_point_observed curve past pc state rAt correct
  exact ⟨t, decisionTrace u, replay, decided, bound⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
