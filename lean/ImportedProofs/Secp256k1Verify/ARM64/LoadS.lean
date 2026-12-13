import ImportedProofs.Secp256k1Verify.ARM64.SignatureStore
import ImportedProofs.Secp256k1Verify.ARM64.SignatureCompare

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Linked (PureOperation LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

structure LoadS (s t : State) : Prop where
  limbs : loadedLimbs t = digestWords t.mem (s.readReg64 .x21 + 32#64)
  flag : t.readReg64 .x13 = anyLimb (loadedLimbs t)
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  order : t.readReg64 .x26 = s.readReg64 .x26
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  pc : t.pc = s.pc + 52#64
  memory : t.mem = writeLimbs s.mem (s.sp + 544#64) (loadedLimbs s)
  stack : t.sp = s.sp
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
private theorem read_s_core (s : State) (permissions : FourWords s (s.readReg64 .x21 + 32#64)) :
    let t := runDecoded ([address .x15 .x21 32] ++ loadBE .x15 ++ testZero) s
    loadedLimbs t = digestWords s.mem (s.readReg64 .x21 + 32#64) ∧
    t.readReg64 .x13 = anyLimb (loadedLimbs t) ∧ t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.pc = s.pc + 40#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  obtain ⟨a, b, c, d⟩ := permissions
  simp (config := {decide := true}) [State.readReg64, RegFile.read, BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [loadBE, testZero, address, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, execDataProc1, State.writeReg, State.readReg,
    State.readReg64, State.writeReg64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.advancePC, RegFile.write, RegFile.read, Reg.x9,
    Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x21,
    a, b, c, d, BitVec.add_assoc, evalLogical, shiftVal, shift64, loadedLimbs, anyLimb,
    Crypto.Kzg.FrFromDigest.digestWords, reverse_load_word]

theorem load_s_effect (s : State) (writable : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem (s.sp + 544#64))
    (readable : FourWords s (s.readReg64 .x21 + 32#64)) :
    LoadS s (runDecoded loadS s) := by
  let stored := runDecoded (storeScalar 544) s
  have save : StoredScalar s stored 544 := store_scalar s 544 (by decide) writable
  have reads : FourWords stored (stored.readReg64 .x21 + 32#64) := by
    obtain ⟨a, b, c, d⟩ := readable
    have keep p (read : s.mem.canRead p 8 = true) : stored.mem.canRead p 8 = true := by
      rw [save.memory]
      exact writeWords_canRead _ _ _ _ _ _ read
    rw [save.signature]
    exact ⟨keep _ a, keep _ b, keep _ c, keep _ d⟩
  obtain ⟨limbs, flag, result, output, order, signature, hash, pc, memory, stack, live⟩ := read_s_core stored reads
  have split : loadS = storeScalar 544 ++ ([address .x15 .x21 32] ++ loadBE .x15 ++ testZero) := by
    unfold loadS
    simp only [List.append_assoc]
  rw [split, run_append]
  refine ⟨?_, flag, result.trans save.result, output.trans save.output, order.trans save.order,
    signature.trans save.signature, hash.trans save.hash, ?_, memory.trans save.memory,
    stack.trans save.stack, live.trans save.live⟩
  · rw [limbs, memory, save.signature]
  · rw [pc, save.pc, BitVec.add_assoc]
    rfl

theorem zero_s_step (s : State) :
    execute zeroS s = if s.readReg64 .x13 = 0#64 then s.setPC (s.pc + 0x238#64) else s.advancePC := by
  simp [zeroS, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

theorem zeroS_pure : PureOperation zeroS where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [zero_s_step]; split <;> rfl
  projects := by
    intro s
    rw [zero_s_step, zero_s_step, projection_read64, projection_pc]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [zero_s_step]; split <;> rfl

theorem zeroS_replay {base : Word} {s : State}
    (pc : s.pc = base + 0xc0#64) (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation zeroS s] (execute zeroS s) := by
  apply one_step (.pure zeroS_pure) zeroS_checked (by decide) pc loaded live
  rw [zero_s_step]
  split <;> exact live

end Discv5.Imported.Secp256k1Verify.ARM64
