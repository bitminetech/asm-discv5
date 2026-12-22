import ImportedProofs.Secp256k1Sign.WhoAcceptedARM64
import ImportedProofs.Secp256k1Sign.WhoLateARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000


open Discv5.RecordChange.ARM64 (linear)
open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64

def PlainArgs (l : LinkLayout) (e : Edge) : Prop :=
  ∀ (s : State) (base : Address), s.pc = base + BitVec.ofNat 64 (offset (.args e)) →
    let ops := block l (.args e)
    let t := runDecoded ops s
    t.pc = base + BitVec.ofNat 64 (site e) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      decodedEvents ops s = linear s.pc s.sp (ops.map fun _ => [])

theorem plain_copy_local (l : LinkLayout) : PlainArgs l .copyLocal := by
  intro s base ip
  have shape := prepare_copy_local s
  dsimp only
  rw [show block l (.args .copyLocal) = copyLocalArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyLocalArgs,event_cons,imm,
      event_cons,add_offset,
      event_cons,address_effect,
      event_cons,imm]
    rfl

theorem plain_copy_remote (l : LinkLayout) : PlainArgs l .copyRemote := by
  intro s base ip
  have shape := prepare_copy_remote s
  dsimp only
  rw [show block l (.args .copyRemote) = copyRemoteArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyRemoteArgs,event_cons,move_effect,
      event_cons,imm]
    rfl

theorem plain_derive (l : LinkLayout) : PlainArgs l .derive := by
  intro s base ip
  have shape := prepare_derive s
  dsimp only
  rw [show block l (.args .derive) = deriveArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [deriveArgs,event_cons,imm,
      event_cons,add_offset,
      event_cons,address_effect,
      event_cons,move_effect,
      event_cons,imm,
      event_cons,add_offset,
      event_cons,imm,
      event_cons,add_offset]
    rfl

theorem plain_sign (l : LinkLayout) : PlainArgs l .sign := by
  intro s base ip
  have shape := prepare_sign s
  dsimp only
  rw [show block l (.args .sign) = signArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [signArgs,event_cons,imm,
      event_cons,add_offset,
      event_cons,address_effect,
      event_cons,move_effect,
      event_cons,imm,
      event_cons,add_offset,
      event_cons,move_effect,
      event_cons,address_effect]
    rfl

theorem plain_copy_point (l : LinkLayout) : PlainArgs l .copyPoint := by
  intro s base ip
  have shape := prepare_copy_point s
  dsimp only
  rw [show block l (.args .copyPoint) = copyPointArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyPointArgs,event_cons,address_effect,
      event_cons,imm,
      event_cons,add_offset,
      event_cons,imm]
    rfl

theorem plain_install (l : LinkLayout) : PlainArgs l .install := by
  intro s base ip
  have shape := prepare_install s
  dsimp only
  rw [show block l (.args .install) = installArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [installArgs,event_cons,move_effect,
      event_cons,move_effect,
      event_cons,address_effect,
      event_cons,imm,
      event_cons,add_offset,
      event_cons,imm,
      event_cons,add_offset]
    rfl

theorem plain_copy_id (l : LinkLayout) : PlainArgs l .copyId := by
  intro s base ip
  have shape := prepare_copy_id s
  dsimp only
  rw [show block l (.args .copyId) = copyIdArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyIdArgs,event_cons,address_effect,
      event_cons,address_effect,
      event_cons,imm]
    rfl

theorem plain_store_counter (l : LinkLayout) : PlainArgs l .storeCounter := by
  intro s base ip
  have shape := prepare_store_counter s
  dsimp only
  rw [show block l (.args .storeCounter) = storeCounterArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [storeCounterArgs,event_cons,address_effect,
      event_cons,imm,
      event_cons,imm]
    rfl

theorem plain_draw_tail (l : LinkLayout) : PlainArgs l .drawTail := by
  intro s base ip
  have shape := draw_suffix s
  dsimp only
  rw [show block l (.args .drawTail) = (drawArgs .suffix) from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [drawArgs,event_cons,move_effect,
      event_cons,address_effect,
      event_cons,imm]
    rfl

theorem plain_message (l : LinkLayout) : PlainArgs l .message := by
  intro s base ip
  have shape := prepare_message s
  dsimp only
  rw [show block l (.args .message) = messageArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [messageArgs,event_cons,move_effect,
      event_cons,move_effect]
    rfl

theorem plain_send (l : LinkLayout) : PlainArgs l .send := by
  intro s base ip
  have shape := prepare_send s
  dsimp only
  rw [show block l (.args .send) = sendArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [sendArgs,event_cons,move_effect,
      event_cons,address_effect]
    rfl

theorem plain_copy_nonce (l : LinkLayout) : PlainArgs l .copyNonce := by
  intro s base ip
  have shape := prepare_copy_nonce s
  dsimp only
  rw [show block l (.args .copyNonce) = copyNonceArgs from rfl]
  refine ⟨?_,shape.2.2.2.1,shape.2.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyNonceArgs,event_cons,address_effect,
      event_cons,address_effect,
      event_cons,imm]
    rfl

end Discv5.OnWhoareyou.ARM64
