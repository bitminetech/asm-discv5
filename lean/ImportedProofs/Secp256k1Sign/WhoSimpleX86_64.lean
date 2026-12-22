import ImportedProofs.Secp256k1Sign.WhoAcceptedX86_64
import ImportedProofs.Secp256k1Sign.WhoLateX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000


def plainTrace : List Instr → Val → List Event
  | [], _ => []
  | i :: rest, pc => (pc,i,[]) :: plainTrace rest (pc + BitVec.ofNat 64 i.len)

def PlainArgs (l : LinkLayout) (e : Edge) : Prop :=
  ∀ (s : Cpu) (base : Val), s.ms = none → s.rip = base + BitVec.ofNat 64 (offset (.args e)) →
    let ops := block l (.args e)
    let t := execute ops s
    t.rip = base + BitVec.ofNat 64 (site e) ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.mem = s.mem ∧ t.ms = none ∧ parentTrace ops s = plainTrace ops s.rip

theorem plain_copy_local (l : LinkLayout) : PlainArgs l .copyLocal := by
  intro s base ok ip
  have shape := prepare_copy_local s ok
  dsimp only
  rw [show block l (.args .copyLocal) = copyLocalArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyLocalArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
    rfl

theorem plain_copy_remote (l : LinkLayout) : PlainArgs l .copyRemote := by
  intro s base ok ip
  have shape := prepare_copy_remote s ok
  dsimp only
  rw [show block l (.args .copyRemote) = copyRemoteArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyRemoteArgs,parentTrace,move_effect _ .rdi .rax ok,
      parentTrace,move_effect _ .rsi .rbx (by exact ok)]
    rfl

theorem plain_derive (l : LinkLayout) : PlainArgs l .derive := by
  intro s base ok ip
  have shape := prepare_derive s ok
  dsimp only
  rw [show block l (.args .derive) = deriveArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [deriveArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl,
      parentTrace,move_effect _ .rdx .r14 (by exact ok),
      parentTrace,step_lea .q .rcx _ (by exact ok) rfl]
    rfl

theorem plain_sign (l : LinkLayout) : PlainArgs l .sign := by
  intro s base ok ip
  have shape := prepare_sign s ok
  dsimp only
  rw [show block l (.args .sign) = signArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [signArgs,parentTrace,step_lea .q .r12 _ ok rfl,
      parentTrace,move_effect _ .rdi .rbp (by exact ok),
      parentTrace,move_effect _ .rsi .r14 (by exact ok),
      parentTrace,step_lea .q .rdx _ (by exact ok) rfl,
      parentTrace,move_effect _ .rcx .rbx (by exact ok)]
    rfl

theorem plain_copy_point (l : LinkLayout) : PlainArgs l .copyPoint := by
  intro s base ok ip
  have shape := prepare_copy_point s ok
  dsimp only
  rw [show block l (.args .copyPoint) = copyPointArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyPointArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
    rfl

theorem plain_install (l : LinkLayout) : PlainArgs l .install := by
  intro s base ok ip
  have shape := prepare_install s ok
  dsimp only
  rw [show block l (.args .install) = installArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [installArgs,parentTrace,move_effect _ .rdi .r15 ok,
      parentTrace,move_effect _ .rsi .rbx (by exact ok),
      parentTrace,step_lea .q .rdx _ (by exact ok) rfl,
      parentTrace,step_lea .q .rcx _ (by exact ok) rfl]
    rfl

theorem plain_copy_id (l : LinkLayout) : PlainArgs l .copyId := by
  intro s base ok ip
  have shape := prepare_copy_id s ok
  dsimp only
  rw [show block l (.args .copyId) = copyIdArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyIdArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
    rfl

theorem plain_store_counter (l : LinkLayout) : PlainArgs l .storeCounter := by
  intro s base ok ip
  have shape := prepare_store_counter s ok
  dsimp only
  rw [show block l (.args .storeCounter) = storeCounterArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [storeCounterArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_mov_reg_imm .d .rsi 1 (by exact ok)]
    rfl

theorem plain_draw_tail (l : LinkLayout) : PlainArgs l .drawTail := by
  intro s base ok ip
  have shape := draw_suffix s ok
  dsimp only
  rw [show block l (.args .drawTail) = (drawArgs .suffix) from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [drawArgs,parentTrace,move_effect _ .rdi .rbp ok,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
    rfl

theorem plain_message (l : LinkLayout) : PlainArgs l .message := by
  intro s base ok ip
  have shape := prepare_message s ok
  dsimp only
  rw [show block l (.args .message) = messageArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [messageArgs,parentTrace,move_effect _ .rdi .r15 ok]
    rfl

theorem plain_send (l : LinkLayout) : PlainArgs l .send := by
  intro s base ok ip
  have shape := prepare_send s ok
  dsimp only
  rw [show block l (.args .send) = sendArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [sendArgs,parentTrace,move_effect _ .rdi .r15 ok]
    rfl

theorem plain_copy_nonce (l : LinkLayout) : PlainArgs l .copyNonce := by
  intro s base ok ip
  have shape := prepare_copy_nonce s ok
  dsimp only
  rw [show block l (.args .copyNonce) = copyNonceArgs from rfl]
  refine ⟨?_,shape.2.2.2.2.1,shape.2.2.2.1,shape.2.1,?_⟩
  · rw [shape.1,ip,BitVec.add_assoc]
    rfl
  · rw [copyNonceArgs,parentTrace,step_lea .q .rdi _ ok rfl,
      parentTrace,step_lea .q .rsi _ (by exact ok) rfl]
    rfl

end Discv5.OnWhoareyou.X86_64
