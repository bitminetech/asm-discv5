import ImportedProofs.Secp256k1ECDH.X86_64.Front
import ImportedProofs.Secp256k1PointAffine.X86_64.Code
import Proofs.P256ModPow.X86CopyAccess
import Proofs.P256PointLoad.X86Paths

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Secp256k1PointAffine.X86_64 (leaq)

open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Secp256k1PublicKey.X86_64 (decodeChunk)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X25519.Mul.X86_64 (writes)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

def keyStores : List Instr :=
  [saveWord .rsp 192 .r8 8, saveWord .rsp 200 .r9 8, saveWord .rsp 208 .r10 8, saveWord .rsp 216 .r11 8]
def mulArguments : List Instr := [leaq .rdi .rsp 96 5, leaq .rsi .rsp 192 8, leaq .rdx .rsp 0]
def affineArguments : List Instr := [leaq .rdi .rsp 224 8, leaq .rsi .rsp 96 5]
def publish : List Instr := ((instructions.drop 51).take 21).filterMap decodeChunk

set_option maxRecDepth 16000 in
theorem preparations_checked :
    checkFragment 0x8a keyStores = true ∧
    checkFragment 0xaa mulArguments = true ∧ checkFragment 0xc0 affineArguments = true ∧
    checkFragment 0xd2 publish = true ∧ publish.length = 21 := by decide +kernel

structure Arguments (s t : Cpu) (distance dst input : Val) : Prop where
  pc : t.rip = s.rip + distance
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r12 = s.regs.get .r12
  dst : t.regs.get .rdi = s.regs.get .rsp + dst
  input : t.regs.get .rsi = s.regs.get .rsp + input
  live : t.ms = s.ms

set_option linter.unusedSimpArgs false in
theorem mul_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (execute mulArguments s) 17#64 96#64 192#64 ∧
      (execute mulArguments s).regs.get .rdx = s.regs.get .rsp := by
  simp only [mulArguments, leaq, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [Ea.offset, Cpu.getReg, Regs.get_set_ne, Value.writeView,
      Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem affine_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (execute affineArguments s) 13#64 224#64 96#64 := by
  simp only [affineArguments, leaq, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl, step_lea _ _ _ (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [Ea.offset, Cpu.getReg, Regs.get_set_ne, Value.writeView,
      Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]

def keyed (s : Cpu) : Mem :=
  writes s.mem (s.regs.get .rsp + 192#64) (fun i =>
    (#[s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11])[i]!) 4

set_option linter.unusedSimpArgs false in
theorem store_key (s : Cpu) (live : s.ms = none) :
    execute keyStores s = {s with mem := keyed s, rip := s.rip + 32#64} := by
  simp only [keyStores, execute, List.foldl_cons, List.foldl_nil]
  rw [save_word_effect s .rsp 192 .r8 8 live]
  rw [save_word_effect _ .rsp 200 .r9 8 (by exact live)]
  rw [save_word_effect _ .rsp 208 .r10 8 (by exact live)]
  rw [save_word_effect _ .rsp 216 .r11 8 (by exact live)]
  simp (config := {decide := true}) [keyed, writes, BitVec.add_assoc]

end Discv5.Imported.Secp256k1ECDH.X86_64
