import ImportedProofs.Secp256k1LiftX.X86_64.Code
import Proofs.P256PointLoad.X86Finish

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointLoad.X86_64
  (scanWord xorCoordinate join errorStatus slotWords assign assignLogic loadState xorState joinState
    load_step xor_step join_step error_step)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

def compareSquare : List Instr :=
  [scanWord .r8 96, scanWord .r9 104, scanWord .r10 112, scanWord .r11 120,
   xorCoordinate .r8 32 5, xorCoordinate .r9 40 5, xorCoordinate .r10 48 5, xorCoordinate .r11 56 5,
   join .r8 .r9, join .r10 .r11, join .r8 .r10, errorStatus]

def rejectSquare : Instr := ⟨.jcc .ne 0xe9#64, 6⟩
def squareCode : List Instr := compareSquare ++ [rejectSquare]

theorem square_code_matches :
    ((instructions.drop 67).take 13).mapM decodeChunk = some squareCode ∧
      byteLength (instructions.take 67) = 0x10f ∧ byteLength (instructions.take 80) = 0x14b := by
  decide +kernel

private def scanState (s : Cpu) : Cpu :=
  let loaded := loadState (loadState (loadState (loadState s .r8 96) .r9 104) .r10 112) .r11 120
  let mixed := xorState (xorState (xorState (xorState loaded .r8 32 5) .r9 40 5) .r10 48 5) .r11 56 5
  let merged := joinState (joinState (joinState mixed .r8 .r9) .r10 .r11) .r8 .r10
  assign merged .rax 5#64 5

private theorem scan_symbolic (s : Cpu) (live : s.ms = none) : execute compareSquare s = scanState s := by
  simp only [compareSquare, execute, List.foldl_cons, List.foldl_nil]
  simp only [load_step, xor_step, join_step, error_step, show ∀ a r k, (loadState a r k).ms = a.ms from fun _ _ _ => rfl,
    show ∀ a r k n, (xorState a r k n).ms = a.ms from fun _ _ _ _ => rfl,
    show ∀ a r q, (joinState a r q).ms = a.ms from fun _ _ _ => rfl, live, scanState]

structure SquareScan (s t : Cpu) : Prop where
  accepts : t.flags.zf = true ↔ slotWords s 96 = slotWords s 32
  status : t.regs.get .rax = 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  modulus : t.regs.get .r15 = s.regs.get .r15
  parity : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 54#64
  running : t.ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem scan_square (s : Cpu) (live : s.ms = none) : SquareScan s (execute compareSquare s) := by
  rw [scan_symbolic s live]
  have maskEquiv := mask_zero (slotWords s 96) (slotWords s 32)
  constructor <;> simp (config := {decide := true}) only [scanState, loadState, xorState, joinState, assign,
    assignLogic, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    slotWords, BitVec.add_assoc, BitVec.reduceAdd, beq_iff_eq, live]
  all_goals first | rfl | simpa only [slotWords, differenceMask, BitVec.add_assoc, BitVec.reduceAdd] using maskEquiv

private theorem reject_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 239#64) = true) :
    step rejectSquare s = s.setRip (s.rip + if s.flags.zf then 6#64 else 239#64) := by
  unfold rejectSquare
  rw [step_jcc _ _ live (fun _ => by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target)]
  cases flags : s.flags.zf <;> simp [Cc.eval, flags, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

theorem square_keeps_input (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 293#64) = true) :
    (execute squareCode s).regs.get .rbp = s.regs.get .rbp := by
  have scan := scan_square s live
  have near : canonical ((execute compareSquare s).rip + 239#64) = true := by
    rw [scan.pc, BitVec.add_assoc]
    exact target
  have gate : execute squareCode s = step rejectSquare (execute compareSquare s) := by
    simp [squareCode, execute, List.foldl_append]
  rw [gate, reject_effect _ scan.running near]
  change (execute compareSquare s).regs.get .rbp = _
  rw [scan_symbolic s live]
  simp (config := {decide := true}) only [scanState, loadState, xorState, joinState,
    assign, assignLogic, Regs.get_set_ne]

noncomputable section
local instance (a b : Crypto.P256.ModAdd.Words) : Decidable (a = b) := Classical.propDecidable _

theorem square_gate (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 293#64) = true) :
    let t := execute squareCode s
    t.rip = s.rip + (if slotWords s 96 = slotWords s 32 then 60#64 else 293#64) ∧
      t.mem = s.mem ∧ t.regs.get .rax = 5#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r15 = s.regs.get .r15 ∧
      t.regs.get .r12 = s.regs.get .r12 ∧ t.ms = none := by
  dsimp only
  have scan := scan_square s live
  have canonicalTarget : canonical ((execute compareSquare s).rip + 239#64) = true := by
    rw [scan.pc, BitVec.add_assoc]
    exact target
  have executeGate : execute squareCode s = step rejectSquare (execute compareSquare s) := by
    simp [squareCode, execute, List.foldl_append]
  rw [executeGate, reject_effect _ scan.running canonicalTarget]
  refine ⟨?_, scan.memory, scan.status, scan.stack, scan.output, scan.modulus, scan.parity, scan.running⟩
  change (execute compareSquare s).rip + _ = _
  rw [scan.pc]
  by_cases equal : slotWords s 96 = slotWords s 32
  · rw [if_pos ((scan.accepts).2 equal), if_pos equal, BitVec.add_assoc]
    rfl
  · have neq : ¬ (execute compareSquare s).flags.zf = true := fun h => equal ((scan.accepts).1 h)
    rw [if_neg neq, if_neg equal, BitVec.add_assoc]
    rfl

end
end Discv5.Imported.Secp256k1LiftX.X86_64
