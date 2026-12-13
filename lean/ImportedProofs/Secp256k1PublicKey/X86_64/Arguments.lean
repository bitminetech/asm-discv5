import ImportedProofs.Secp256k1PublicKey.X86_64.Fragment

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Secp256k1PointAffine.X86_64 (leaq)

def scalarAndGenerator : List Instr := ((instructions.drop 34).take 30).filterMap decodeChunk
def mulArguments : List Instr := [leaq .rdi .rsp 128 8, leaq .rsi .rsp 0, leaq .rdx .rsp 32 5]
def affineArguments : List Instr := [leaq .rdi .rsp 224 8, leaq .rsi .rsp 128 8]
def publish : List Instr := ((instructions.drop 71).take 21).filterMap decodeChunk

set_option maxRecDepth 16000 in
theorem preparations_checked :
    checkFragment 0x71 scalarAndGenerator = true ∧ scalarAndGenerator.length = 30 ∧
    checkFragment 0xfd mulArguments = true ∧ checkFragment 0x113 affineArguments = true ∧
    checkFragment 0x128 publish = true ∧ publish.length = 21 := by decide +kernel

structure Arguments (s t : Cpu) (distance dst input : Val) : Prop where
  pc : t.rip = s.rip + distance
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  dst : t.regs.get .rdi = s.regs.get .rsp + dst
  input : t.regs.get .rsi = s.regs.get .rsp + input
  live : t.ms = s.ms

set_option linter.unusedSimpArgs false in
theorem mul_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (execute mulArguments s) 17#64 128#64 0#64 ∧
      (execute mulArguments s).regs.get .rdx = s.regs.get .rsp + 32#64 := by
  simp only [mulArguments, leaq, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [Ea.offset, Cpu.getReg, Regs.get_set_ne, Value.writeView,
      Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem affine_arguments (s : Cpu) (live : s.ms = none) :
    Arguments s (execute affineArguments s) 16#64 224#64 128#64 := by
  simp only [affineArguments, leaq, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl, step_lea _ _ _ (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [Ea.offset, Cpu.getReg, Regs.get_set_ne, Value.writeView,
      Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PublicKey.X86_64
