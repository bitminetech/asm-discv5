import ImportedProofs.Secp256k1LiftX.X86_64.Linked
import Proofs.X25519Invert.X86RoundFrame
import Proofs.P256PointLoad.X86Finish
import Proofs.Poly1305.X86BlocksAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Invert.X86_64 (testLowBit test_data test_regs)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect execute_append)

private def loadLow : Instr := loadWord .rax .rsp 96#64 5
private def mixTag : Instr := ⟨.bin .xor .q (.reg .rax) (.reg .r12), 3⟩
def parityBranch : Instr := ⟨.jcc .e 74#64, 2⟩
def parityCode : List Instr := [loadLow, mixTag, testLowBit, parityBranch]

theorem parity_events (s : Cpu) : Crypto.Poly1305.X86_64.dataEvents parityCode s =
    some [⟨false, s.regs.get .rsp + 96#64, 8⟩] := by
  have seen : Crypto.Poly1305.X86_64.localAccesses s loadLow =
      some [⟨false, s.regs.get .rsp + 96#64, 8⟩] := by
    simp [loadLow, loadWord, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  have rest (t : Cpu) : Crypto.Poly1305.X86_64.dataEvents [mixTag, testLowBit, parityBranch] t =
      some [] := rfl
  rw [parityCode, Crypto.Poly1305.X86_64.dataEvents, seen, rest]
  rfl

theorem parity_grants {a : Crypto.Baseline.Authority} (s : Cpu)
    (word : Crypto.Kzg.FrMul.X86_64.DataPermitted a ⟨false, s.regs.get .rsp + 96#64, 8⟩) :
    Crypto.Poly1305.X86_64.DataGrants a parityCode s := by
  refine ⟨⟨[⟨false, s.regs.get .rsp + 96#64, 8⟩], ?_, ?_⟩, ?_⟩
  · simp [loadLow, loadWord, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  · intro access member
    have same := List.mem_singleton.mp member
    rw [same]
    exact word
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem parity_code_matches :
    ((instructions.drop 89).take 4).mapM decodeChunk = some parityCode ∧
      byteLength (instructions.take 89) = 0x195 ∧ byteLength (instructions.take 93) = 0x1a1 := by
  decide +kernel

def matchingParity (s : Cpu) : Prop :=
  (s.mem.readSize .q (s.regs.get .rsp + 96#64)).getLsbD 0 = (s.regs.get .r12).getLsbD 0

instance (s : Cpu) : Decidable (matchingParity s) := inferInstanceAs (Decidable (_ = _))

private theorem equal_bits (a b : Bool) : (!(a ^^ b)) = decide (a = b) := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem parity_gate (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 86#64) = true) :
    let t := execute parityCode s
    t.rip = s.rip + (if matchingParity s then 86#64 else 12#64) ∧
      t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r15 = s.regs.get .r15 ∧ t.ms = none ∧
      (∀ r, r ≠ .rax → t.regs.get r = s.regs.get r) := by
  let loaded := step loadLow s
  let mixed := step mixTag loaded
  let tested := step testLowBit mixed
  have loadedState : loaded =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + 96#64)), rip := s.rip + 5#64} :=
    load_word_effect s .rax .rsp 96#64 5 live
  have liveLoaded : loaded.ms = none := by rw [loadedState]; exact live
  have mixState : mixed = Crypto.P256.PointLoad.X86_64.assignLogic loaded .rax
      (loaded.regs.get .rax ^^^ loaded.regs.get .r12) 3 := by
    change step mixTag loaded = _
    rw [mixTag, step_xor_reg_op .q .rax false (.reg .r12) liveLoaded rfl]
    simp [Crypto.P256.PointLoad.X86_64.assignLogic, Crypto.P256.PointLoad.X86_64.assign,
      Cpu.readOperand, Cpu.getReg, Value.writeView_q, Value.trunc_q]
  have liveMixed : mixed.ms = none := by rw [mixState]; exact liveLoaded
  have check := test_data mixed liveMixed
  have registers := test_regs mixed liveMixed
  have testedPC : tested.rip = s.rip + 10#64 := by
    rw [show tested.rip = mixed.rip + 2#64 from check.2.1, mixState, loadedState]
    simp [Crypto.P256.PointLoad.X86_64.assignLogic, Crypto.P256.PointLoad.X86_64.assign, BitVec.add_assoc]
  have testedMem : tested.mem = s.mem := by
    rw [show tested.mem = mixed.mem from check.2.2.2, mixState, loadedState]
    rfl
  have mixedWord : mixed.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 96#64) ^^^ s.regs.get .r12 := by
    rw [mixState, loadedState]
    simp (config := {decide := true}) [Crypto.P256.PointLoad.X86_64.assignLogic,
      Crypto.P256.PointLoad.X86_64.assign, Regs.get_set_same, Regs.get_set_ne]
  have keeps (r : GPR) (away : r ≠ .rax) : tested.regs.get r = s.regs.get r := by
    rw [show tested.regs = mixed.regs from registers, mixState, loadedState]
    simp [Crypto.P256.PointLoad.X86_64.assignLogic, Crypto.P256.PointLoad.X86_64.assign,
      Regs.get_set_ne, Ne.symm away]
  have branchTarget : canonical (tested.rip + 2#64 + 74#64) = true := by
    rw [testedPC, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have expression : execute parityCode s = step parityBranch tested := rfl
  have condition : Cc.e.eval tested.flags = decide (matchingParity s) := by
    change Cc.e.eval (step testLowBit mixed).flags = _
    rw [check.1, mixedWord, BitVec.getLsbD_xor]
    exact equal_bits _ _
  have run : execute parityCode s = tested.setRip (tested.rip + if matchingParity s then 76#64 else 2#64) := by
    rw [expression, parityBranch, step_jcc _ _ check.2.2.1 (fun _ => branchTarget), condition]
    by_cases same : matchingParity s <;> simp [same, BitVec.add_assoc, BitVec.reduceAdd, Cpu.setRip, tested]
  dsimp only
  rw [run]
  refine ⟨?_, testedMem, keeps .rsp (by decide), keeps .rbx (by decide), keeps .r15 (by decide), check.2.2.1, keeps⟩
  change tested.rip + _ = _
  rw [testedPC]
  by_cases same : matchingParity s <;> simp [same, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.Imported.Secp256k1LiftX.X86_64
