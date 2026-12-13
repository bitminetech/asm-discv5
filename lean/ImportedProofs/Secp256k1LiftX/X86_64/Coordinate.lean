import ImportedProofs.Secp256k1LiftX.X86_64.Code
import Proofs.P256PointLoad.X86Range

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (CheckedCoordinate rangeCheck read_and_check limbs modulusWordsAt)

def coordinateCode : List Instr := rangeCheck 1 0x1bc#64

theorem coordinate_code_matches :
    ((instructions.drop 15).take 18).mapM decodeChunk = some coordinateCode ∧
      byteLength (instructions.take 15) = 0x36 ∧
      byteLength (instructions.take 33) = 0x78 := by
  decide +kernel

theorem coordinate_dispatch (s : Cpu) (live : s.ms = none)
    (destination : canonical (s.rip + 510#64) = true) :
    let x := digestWords (byteView s.mem) (s.regs.get .rbp + 1#64)
    let out := execute coordinateCode s
    out.rip = s.rip + (if x.value < (modulusWordsAt s).value then 66#64 else 510#64) ∧
      limbs out = x ∧ out.mem = s.mem ∧ out.regs.get .rax = 5#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r15 = s.regs.get .r15 ∧
      out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .rbx = s.regs.get .rbx ∧ out.ms = none := by
  have target : canonical (s.rip + 66#64 + 0x1bc#64) = true := by
    rw [BitVec.add_assoc]
    exact destination
  have effect : CheckedCoordinate 1 0x1bc#64 s (execute coordinateCode s) :=
    read_and_check s 1 0x1bc#64 live target
  dsimp only
  refine ⟨?_, effect.words, effect.memory, effect.status, effect.stack, effect.pool,
    effect.input, effect.output, effect.live⟩
  rw [effect.next]
  split
  · rw [BitVec.add_zero]
  · rw [BitVec.add_assoc]; rfl

end Discv5.Imported.Secp256k1LiftX.X86_64
