import ImportedProofs.Discv5OnNodes.ARM64Load
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {u : State}

theorem load_return {ys} (entry : LoadBE.ARM64.Entry s 8)
    (run : LoadBE.ARM64.Completed s t ys) : Returned s t := by
  obtain ⟨pc,sp,live,env⟩ := ARM64.discv5_load_be.equal.abi s 8 t ys entry run
  refine ⟨pc,sp,live,?_,?_⟩
  · intro r lo hi
    have reg := env.otherRegisters r (by intro e; subst r; contradiction) (by intro e; subst r; contradiction) (by intro e; subst r; contradiction) (by intro e; subst r; contradiction)
    have ne : r ≠ 31#5 := by intro e; subst r; contradiction
    simp [State.readReg64,ne,reg]
  · apply PacketEncode.ARM64.platform_of_kept
    · have eq := congrArg NodeFind.ARM64.keptMachine env.ambientEq
      exact eq
    · exact env.otherRegisters 18 (by decide) (by decide) (by decide) (by decide)

end Discv5.OnNodes.ARM64
