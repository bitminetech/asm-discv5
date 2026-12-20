import Models.Discv5RecordChange
import ImportedProofs.Secp256k1Sign.WrapperX86_64
import X86.Effects

namespace Discv5.RecordChange.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Discv5.IDSign.X86_64 (decodeChunk)

set_option maxHeartbeats 18000000
set_option maxRecDepth 42000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,20,24,31,34,41,46,51,56,58,61,65,70,72,75,79,83,87,91,96,99,
   101,105,108,113,116,118,121,126,128,132,139,142,147,152,156,158,160,162,164,165,166]

def chunks : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [167])).map fun (i,j) => bytes.toArray.extract i j

def decoded := decodeSequence decodeChunk Instr.len (byteLength chunks) 0 chunks
def decodeAt := instructionAt decoded

theorem linked :
    chunks.flatMap Array.toList = bytes ∧
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 chunks
      (calls.map fun e => (site e, -Int.ofNat (distance e))) 166 = true := by decide +kernel

def branch (e : Call) : Instr :=
  ⟨.call (.rel (-BitVec.ofNat 64 (distance e + site e + 5))), 5⟩

theorem call_decoded (e : Call) :
    decodeAt (site e) = some (branch e) ∧ site e + 5 ≤ byteLength chunks := by
  cases e <;> decide +kernel

def enter (e : Call) (base : Val) (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
  mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site e + 5))
  rip := base - BitVec.ofNat 64 (distance e)
}

theorem call_effect (e : Call) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (site e))
    (canonicalEntry : canonical (base - BitVec.ofNat 64 (distance e)) = true) :
    step (branch e) s = enter e base s := by
  let disp := -BitVec.ofNat 64 (distance e + site e + 5)
  have target : s.rip + 5#64 + disp = base - BitVec.ofNat 64 (distance e) := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    cases e <;> rfl
  rw [branch, step_call_rel disp live (target.symm ▸ canonicalEntry), target, pc, enter,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end Discv5.RecordChange.X86_64
