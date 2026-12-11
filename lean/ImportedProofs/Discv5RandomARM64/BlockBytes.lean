import ImportedProofs.Discv5RandomARM64.Block
import Proofs.Discv5CopyARM64Memory

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState read64_eq_of_cells read64_byte)
open Discv5.ARM64.SHA256 (LinkedCall)
open Discv5.Copy.ARM64 (readBytes readBytes_length)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem read_bytes_at (m : Memory) (src : Word) (n i : Nat) (within : i < n) :
    (readBytes m src n)[i]'(by rwa [readBytes_length]) = m.read8 (src + BitVec.ofNat 64 i) := by
  induction n generalizing src i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes,List.getElem_cons_succ]
      rw [ih _ i (by omega)]
      change m.read8 (src + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm]

theorem sha_digest_byte {s after : State} {sha : Word} {fpcr : BitVec 32}
    {events : List InstructionObservation} (key : KeyAccess s)
    (called : LinkedCall sha (linkState (prepared s) sha) (message s) 64 fpcr after events)
    (i : Nat) (within : i < 32) :
    after.mem.read8 (s.sp + 64#64 + BitVec.ofNat 64 i) =
      ((Reference.block (keyBytes s) (s.mem.read64 (counterAddress s))).get! i).toBitVec := by
  have digestReg := (child_setup s sha key).2.2.1
  have eq := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) called.digest
  rw [digestReg] at eq
  simp only [memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at eq
  rw [eq, ← digest_reference]
  simp only [EthLib.Base.packBytes,ByteArray.get!]
  rw [getElem!_pos _ _ (by simpa using within)]
  rfl

theorem copied_digest_byte {s digestOut copyOut : State} {sha copy : Word} {fpcr : BitVec 32}
    {digestTrace : List InstructionObservation} {events : List Discv5.Copy.ARM64.Observation}
    (key : KeyAccess s)
    (called : LinkedCall sha (linkState (prepared s) sha) (message s) 64 fpcr digestOut digestTrace)
    (ready : Discv5.Copy.ARM64.Entry (copyInput digestOut copy))
    (copied : Discv5.Copy.ARM64.Completed (copyInput digestOut copy) copyOut events)
    (i : Nat) (within : i < min (remaining s) 32) :
    copyOut.mem.read8 ((output s).base + BitVec.ofNat 64 i) =
      (Reference.outputByte (keyBytes s) (s.mem.read64 (counterAddress s)) i).toBitVec := by
  have after := sha_registers key called
  have regs := copy_input_registers digestOut copy
  have bound : i < Discv5.Copy.ARM64.size (copyInput digestOut copy) := by
    rw [regs.length]
    simpa only [remaining, after.remaining] using within
  have values := (_root_.ARM64.discv5_copy.equal.reference _ _ _ ready copied).2
  simp only [Discv5.Copy.reference] at values
  have eq := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) values
  simp only [] at eq
  rw [getElem!_pos _ i (by simpa only [readBytes_length] using bound),
    getElem!_pos _ i (by simpa only [readBytes_length] using bound),
    read_bytes_at _ _ _ _ bound,read_bytes_at _ _ _ _ bound] at eq
  change copyOut.mem.read8 ((copyInput digestOut copy).readReg64 .x0 + BitVec.ofNat 64 i) =
    (copyInput digestOut copy).mem.read8 ((copyInput digestOut copy).readReg64 .x1 + BitVec.ofNat 64 i) at eq
  rw [regs.destination,after.destination,regs.mem,regs.source,after.stack] at eq
  rw [Reference.outputByte_first _ _ _ (by omega)]
  exact eq.trans (sha_digest_byte key called i (by omega))

theorem read64_from_bytes (m : Memory) (p value : Word)
    (h : ∀ k : Fin 8, m.read8 (p + BitVec.ofNat 64 k.val) = value.extractLsb' (8 * k.val) 8) :
    m.read64 p = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let k : Fin 8 := ⟨j / 8, by omega⟩
  have same := h k
  rw [← read64_byte] at same
  have bit := congrArg (fun octet : BitVec 8 => octet.getLsbD (j % 8)) same
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and] at bit
  have location : 8 * k.val + j % 8 = j := by dsimp [k]; omega
  rwa [location] at bit

end Discv5.Random.ARM64
