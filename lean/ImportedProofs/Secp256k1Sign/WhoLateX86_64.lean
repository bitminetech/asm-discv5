import Proofs.Discv5SendMessageX86_64Prefix
import Equal.Discv5StoreBEX86_64
import ImportedProofs.Secp256k1Sign.WhoDrawX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

def storeCounterArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r12 16),5⟩,
   ⟨.mov .d (.reg .rsi) (.imm 1),5⟩,
   ⟨.mov .d (.reg .rdx) (.imm 4),5⟩]

theorem store_counter_decoded (l : LinkLayout) :
    block l (.args .storeCounter) = storeCounterArgs := rfl

theorem prepare_store_counter (s : Cpu) (ok : s.ms = none) :
    let t := execute storeCounterArgs s
    t.rip = s.rip + 15 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r12 + 16 ∧
    t.regs.get .rsi = 1 ∧
    t.regs.get .rdx = 4 := by
  simp only [storeCounterArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_mov_reg_imm .d .rsi 1 (by exact ok),
    step_mov_reg_imm .d .rdx 4 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def messageArgs : List Instr :=
  [move .rdi .r15,
   move .rsi .rbx]

theorem message_decoded (l : LinkLayout) :
    block l (.args .message) = messageArgs := rfl

theorem prepare_message (s : Cpu) (ok : s.ms = none) :
    let t := execute messageArgs s
    t.rip = s.rip + 6 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r15 ∧
    t.regs.get .rsi = s.regs.get .rbx := by
  simp only [messageArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .r15 ok,
    move_effect _ .rsi .rbx (by exact ok)]
  simp (config := {decide := true}) [ok,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def sendArgs : List Instr :=
  [move .rdi .r15,
   ⟨.lea .q .rsi (fromReg .rbx 72),4⟩]

theorem send_decoded (l : LinkLayout) :
    block l (.args .send) = sendArgs := rfl

theorem prepare_send (s : Cpu) (ok : s.ms = none) :
    let t := execute sendArgs s
    t.rip = s.rip + 7 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .r15 ∧
    t.regs.get .rsi = s.regs.get .rbx + 72 := by
  simp only [sendArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .r15 ok,
    step_lea .q .rsi _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def copyNonceArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 112),4⟩,
   ⟨.lea .q .rsi (fromReg .r12 16),5⟩,
   ⟨.mov .d (.reg .rdx) (.imm 12),5⟩]

theorem copy_nonce_decoded (l : LinkLayout) :
    block l (.args .copyNonce) = copyNonceArgs := rfl

theorem prepare_copy_nonce (s : Cpu) (ok : s.ms = none) :
    let t := execute copyNonceArgs s
    t.rip = s.rip + 14 ∧
    t.ms = none ∧
    t.flags.df = s.flags.df ∧
    t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .rdi = s.regs.get .rbx + 112 ∧
    t.regs.get .rsi = s.regs.get .r12 + 16 ∧
    t.regs.get .rdx = 12 := by
  simp only [copyNonceArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rdi _ ok rfl,
    step_lea .q .rsi _ (by exact ok) rfl,
    step_mov_reg_imm .d .rdx 12 (by exact ok)]
  simp (config := {decide := true}) [ok,Ea.offset,fromReg,Value.writeView,
    Value.trunc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

open Crypto.X86_64 (byteView)
open Discv5.StoreBE.X86_64 (outputBytes)
open Discv5.SendMessage.X86_64 (PrefixEffect prefix_effect)

theorem write_counter {base : BitVec 64} {s : Cpu} {l : SendMessage.Layout}
    (entry : StoreBE.X86_64.Entry base s)
    (width : (StoreBE.X86_64.output s).size = 4)
    (dst : s.regs.rdi = l.nonce.base)
    (value : s.regs.rsi = 1) :
    ∃ t trace, PrefixEffect base s t trace ∧
      ∀ k < 4, (byteView t.mem).read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt 1 (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect X86_64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have data := eff.bytes
  rw [StoreBE.ethlibEncode_eq_encode] at data
  have eq := congrArg (fun xs => xs[k]?) data
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by simpa using hk : k < (StoreBE.encode (s.regs.rsi) 4).length)] at eq
  apply Option.some.inj
  refine Eq.trans ?_ eq
  unfold outputBytes
  rw [width,List.getElem?_map,List.getElem?_range hk]
  rfl

end Discv5.OnWhoareyou.X86_64
