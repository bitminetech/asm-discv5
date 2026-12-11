import ImportedProofs.Discv5HashRISCV64.KeccakUserPart0
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart1
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart2
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart3
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart4
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart5
import ImportedProofs.Discv5HashRISCV64.KeccakUserPart6

namespace Discv5.Hash.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKeccak256InstructionsStarts : List Nat := keccak256instructionsDecodeStarts0 ++ (keccak256instructionsDecodeStarts1 ++ (keccak256instructionsDecodeStarts2 ++ (keccak256instructionsDecodeStarts3 ++ (keccak256instructionsDecodeStarts4 ++ (keccak256instructionsDecodeStarts5 ++ (keccak256instructionsDecodeStarts6))))))

theorem keccak256instructionsDecodeStartsComplete : some (List.range Crypto.Keccak256.RISCV64.instructions.length) = some checkedKeccak256InstructionsStarts := by
  decide +kernel

theorem keccak256instructionsDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedKeccak256InstructionsStarts) : (ChunkImageDecodeAt keccakInstruction Crypto.Keccak256.RISCV64.decodeChunk Crypto.Keccak256.RISCV64.instructions) s off := by
  simp only [checkedKeccak256InstructionsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact keccak256instructionsDecodePart0 s profile off h0
  · exact keccak256instructionsDecodePart1 s profile off h1
  · exact keccak256instructionsDecodePart2 s profile off h2
  · exact keccak256instructionsDecodePart3 s profile off h3
  · exact keccak256instructionsDecodePart4 s profile off h4
  · exact keccak256instructionsDecodePart5 s profile off h5
  · exact keccak256instructionsDecodePart6 s profile off h6

#print axioms keccak256instructionsDecodeStartsComplete
#print axioms keccak256instructionsDecodeAtStarts

end Discv5.Hash.RISCV64
