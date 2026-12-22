import Proofs.Discv5SendMessageRISCV64Prefix
import Equal.Discv5StoreBERISCV64
import Proofs.Discv5PacketEncodeRISCV64SeqCall
import ImportedProofs.Secp256k1Sign.WhoDrawRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 6500000
set_option maxRecDepth 52000

def storeCounterArgs : List Instruction :=
  [⟨.addi 10 19 16,4⟩,
   ⟨.addi 11 0 1,2⟩,
   ⟨.addi 12 0 4,2⟩]

theorem store_counter_decoded (l : LinkLayout) :
    (block l (.args .storeCounter)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      storeCounterArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_store_counter (s : CPU) :
    let t := storeCounterArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 8 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 19 + 16 ∧
    t.reg 11 = 1 ∧
    t.reg 12 = 4 := by
  simp (config := {decide := true}) [storeCounterArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def messageArgs : List Instruction :=
  [⟨.add 10 0 26,2⟩,
   ⟨.add 11 0 9,2⟩]

theorem message_decoded (l : LinkLayout) :
    (block l (.args .message)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      messageArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_message (s : CPU) :
    let t := messageArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 4 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.reg 9 := by
  simp (config := {decide := true}) [messageArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def sendArgs : List Instruction :=
  [⟨.add 10 0 26,2⟩,
   ⟨.addi 11 9 72,4⟩]

theorem send_decoded (l : LinkLayout) :
    (block l (.args .send)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      sendArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_send (s : CPU) :
    let t := sendArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 6 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.reg 9 + 72 := by
  simp (config := {decide := true}) [sendArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def copyNonceArgs : List Instruction :=
  [⟨.addi 10 9 112,4⟩,
   ⟨.addi 11 19 16,4⟩,
   ⟨.addi 12 0 12,2⟩]

theorem copy_nonce_decoded (l : LinkLayout) :
    (block l (.args .copyNonce)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyNonceArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_nonce (s : CPU) :
    let t := copyNonceArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 10 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 9 + 112 ∧
    t.reg 11 = s.reg 19 + 16 ∧
    t.reg 12 = 12 := by
  simp (config := {decide := true}) [copyNonceArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView seqPlacement)
open Discv5.StoreBE.RISCV64 (inputValue)
open Discv5.SendMessage.RISCV64 (PrefixEffect prefix_effect)

theorem write_counter {base : BitVec 64} {s : LogDistance.RISCV64.Machine} {p : Placement} {l : SendMessage.Layout}
    (entry : StoreBE.RISCV64.Entry (seqPlacement p) base s)
    (width : (StoreBE.RISCV64.output s).size = 4)
    (dst : StoreBE.RISCV64.pointer s = l.nonce.base)
    (value : inputValue s = 1) :
    ∃ t trace, PrefixEffect (seqPlacement p) base s t trace ∧
      ∀ k < 4, (ramView p t).read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt 1 (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect RISCV64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have h := eff.bytes ⟨k,hk⟩
  have agree := congrArg (fun xs => xs[k]?) (StoreBE.ethlibEncode_eq_encode (inputValue s) 4)
  dsimp only at agree
  rw [List.getElem?_eq_getElem (by simpa using hk),List.getElem?_eq_getElem (by simpa using hk)] at agree
  exact h.trans (Option.some.inj agree)

end Discv5.OnWhoareyou.RISCV64
