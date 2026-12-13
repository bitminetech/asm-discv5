import ImportedProofs.Secp256k1LiftX.ARM64.Arguments
import Proofs.P256PointLoad.ARMCoordinates

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (writeWords decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)

inductive LocalStore where
  | coordinate
  | one
  | zero

def LocalStore.slot : LocalStore → Word
  | .coordinate => 0#64
  | .one => 128#64
  | .zero => 160#64

def LocalStore.offset : LocalStore → Nat
  | .coordinate => 0x78
  | .one => 0x138
  | .zero => 0x168

def LocalStore.data (store : LocalStore) (s : State) : Words :=
  match store with
  | .coordinate => Crypto.P256.PointLoad.ARM64.limbs s
  | .one => ⟨1, 0, 0, 0⟩
  | .zero => ⟨0, 0, 0, 0⟩

def LocalStore.setup : LocalStore → List Instr
  | .coordinate =>
      [address .x15 .sp 0,
       .stp .W64 .x9 .x10 (.Offset .x15 0), .stp .W64 .x11 .x12 (.Offset .x15 16)]
  | .one =>
      [address .x13 .sp 128, movz .x9 1,
       .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16)]
  | .zero =>
      [address .x13 .sp 160, .stp .W64 .xzr .xzr (.Offset .x13 0),
       .stp .W64 .xzr .xzr (.Offset .x13 16)]

def LocalStore.block : LocalStore → Block
  | .coordinate => .encode
  | .one => .decodeRoot
  | .zero => .negate

def LocalStore.call : LocalStore → Call
  | .coordinate => .encodeX
  | .one => .decodeY
  | .zero => .negateY

theorem LocalStore.code (store : LocalStore) : store.block.ops = store.setup ++ store.call.setup := by
  cases store <;> decide +kernel

structure Stored (s t : State) (store : LocalStore) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + store.slot) (store.data s)
  sp : t.sp = s.sp
  pc : t.pc = s.pc + BitVec.ofNat 64 (store.setup.length * 4)
  status : t.status = s.status
  output : t.readReg64 .x19 = s.readReg64 .x19
  parity : t.readReg64 .x21 = s.readReg64 .x21
  modulus : t.readReg64 .x28 = s.readReg64 .x28

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem LocalStore.effect (store : LocalStore) (s : State)
    (access : WriteBlock s.mem (s.sp + store.slot)) :
    Stored s (runDecoded store.setup s) store := by
  obtain ⟨a, b, c, d⟩ := access
  cases store <;> simp only [LocalStore.slot, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c d
  all_goals constructor <;> simp (config := {decide := true}) [
    LocalStore.slot, LocalStore.setup, LocalStore.data, address, movz, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide,
    Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x15, Arm64.State.setMem, writeLimbs, writeWords, wordAt,
    Crypto.P256.PointLoad.ARM64.limbs, addWithCarry64_add, BitVec.reduceAdd, BitVec.add_assoc, a, b, c, d]

theorem LocalStore.checked (store : LocalStore) :
    checkStraightLine image store.offset store.setup = true := by
  cases store <;> decide +kernel

theorem LocalStore.next_offset (store : LocalStore) :
    store.offset + store.setup.length * 4 = store.call.offset - 16 := by
  cases store <;> decide +kernel

theorem LocalStore.replay (store : LocalStore) {s : State} {base : Word}
    (pc : s.pc = base + BitVec.ofNat 64 store.offset)
    (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (writes : WriteBlock s.mem (s.sp + store.slot)) :
    LinkedExecution (images base) s (decodedEvents store.setup s) (runDecoded store.setup s) ∧
      Stored s (runDecoded store.setup s) store ∧
      (runDecoded store.setup s).pc = base + BitVec.ofNat 64 (store.call.offset - 16) := by
  have result := store.effect s writes
  obtain ⟨_, run⟩ := fragment_replay store.checked pc loaded (result.status.trans live)
  refine ⟨?_, result, ?_⟩
  · rw [← run.decoded_events]
    exact replay_linked (imageAt := images base) (routine := .lift) run (checkStraightLine_permitted store.checked)
  · rw [result.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, store.next_offset]

end Discv5.Imported.Secp256k1LiftX.ARM64
