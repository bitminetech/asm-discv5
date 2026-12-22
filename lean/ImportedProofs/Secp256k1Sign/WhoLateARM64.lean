import Proofs.Discv5SendMessageARM64Prefix
import Equal.Discv5StoreBEARM64
import ImportedProofs.Secp256k1Sign.WhoDrawARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

open private imm from ImportedProofs.Secp256k1Sign.WhoDrawARM64

def storeCounterArgs : List Instr :=
  [address .x0 .x21 16,
   .moveWide .W64 .MOVZ .x1 1 0,
   .moveWide .W64 .MOVZ .x2 4 0]

theorem store_counter_decoded (l : LinkLayout) :
    block l (.args .storeCounter) = storeCounterArgs := rfl

theorem prepare_store_counter (s : State) :
    let t := runDecoded storeCounterArgs s
    t.pc = s.pc + 12 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 .x21 + 16 ∧
    t.readReg64 .x1 = 1 ∧
    t.readReg64 .x2 = 4 := by
  rw [storeCounterArgs,run_cons,address_effect,run_cons,imm,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def messageArgs : List Instr :=
  [mov .x0 (.gpr 28),
   mov .x1 .x19]

theorem message_decoded (l : LinkLayout) :
    block l (.args .message) = messageArgs := rfl

theorem prepare_message (s : State) :
    let t := runDecoded messageArgs s
    t.pc = s.pc + 8 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x1 = s.readReg64 .x19 := by
  rw [messageArgs,run_cons,move_effect,move_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def sendArgs : List Instr :=
  [mov .x0 (.gpr 28),
   address .x1 .x19 72]

theorem send_decoded (l : LinkLayout) :
    block l (.args .send) = sendArgs := rfl

theorem prepare_send (s : State) :
    let t := runDecoded sendArgs s
    t.pc = s.pc + 8 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x1 = s.readReg64 .x19 + 72 := by
  rw [sendArgs,run_cons,move_effect,address_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def copyNonceArgs : List Instr :=
  [address .x0 .x19 112,
   address .x1 .x21 16,
   .moveWide .W64 .MOVZ .x2 12 0]

theorem copy_nonce_decoded (l : LinkLayout) :
    block l (.args .copyNonce) = copyNonceArgs := rfl

theorem prepare_copy_nonce (s : State) :
    let t := runDecoded copyNonceArgs s
    t.pc = s.pc + 12 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 .x19 + 112 ∧
    t.readReg64 .x1 = s.readReg64 .x21 + 16 ∧
    t.readReg64 .x2 = 12 := by
  rw [copyNonceArgs,run_cons,address_effect,run_cons,address_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]


open Discv5.SendMessage.ARM64 (PrefixEffect prefix_effect)

theorem write_counter {base : BitVec 64} {s : State} {l : SendMessage.Layout}
    (entry : StoreBE.ARM64.Entry base s)
    (width : (StoreBE.ARM64.output s).size = 4)
    (dst : s.readReg64 .x0 = l.nonce.base)
    (value : s.readReg64 .x1 = 1) :
    ∃ t trace, PrefixEffect base s t trace ∧
      ∀ k < 4, t.mem.read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt 1 (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect ARM64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have data := eff.bytes
  rw [StoreBE.ethlibEncode_eq_encode] at data
  have eq := congrArg (fun xs => xs[k]?) data
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by simpa using hk : k < (StoreBE.encode (s.readReg64 .x1) 4).length)] at eq
  apply Option.some.inj
  refine Eq.trans ?_ eq
  have split : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl <;> simp [Memory.readBytes,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
