import ImportedProofs.Discv5PacketDecode.RISCV64.SizeGuard

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def ivSites : List Site := (sites1.drop 2).take 5
def ivInstructions : List Instruction :=
  [⟨.load .double 20 9 8, 4⟩, ⟨.add 20 20 9, 2⟩, ⟨.add 10 0 19, 2⟩,
   ⟨.add 11 0 20, 2⟩, ⟨.addi 12 0 16, 2⟩]

def ivArgs (s : CPU) : CPU := run ivInstructions s

theorem iv_instructions : ivSites.filterMap projectedInstruction = ivInstructions := by decide +kernel

theorem iv_shape (s : CPU) :
    (ivArgs s).reg 10 = s.reg 19 ∧
    (ivArgs s).reg 11 = s.reg 9 + s.mem.read64 (s.reg 9 + 8#64) ∧
    (ivArgs s).reg 12 = 16#64 ∧
    (ivArgs s).reg 20 = s.reg 9 + s.mem.read64 (s.reg 9 + 8#64) ∧
    (ivArgs s).reg 21 = s.reg 21 ∧ (ivArgs s).reg 2 = s.reg 2 ∧ (ivArgs s).mem = s.mem := by
  simp only [ivArgs, ivInstructions, run, List.foldl_cons, List.foldl_nil, Instruction.step, Width.load,
    reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true})
  all_goals exact BitVec.add_comm _ _

theorem iv_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 56#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (read : (Access.read (s.reg 9 + 8#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s ivSites (ivArgs s) ∧
    (ivArgs s).pc = linkedAddress linked + 68#64 := by
  have ordered : linearSpans 56 ivSites 68 := by decide +kernel
  have block : ∀ site ∈ ivSites, site ∈ sites linked := by
    intro site member
    have present : site ∈ sites1 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (ivSites.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [iv_instructions]
    change ∀ action ∈ [Access.read (s.reg 9 + 8#64) .double], action.permitted s.mem = true
    intro action h
    rw [List.mem_singleton.mp h]
    exact read
  have path := (LinearMemory.of_trace ordered loaded x grants).replay ordered block
    (image_fits linked) (image_aligned linked) pc
  rw [iv_instructions] at path
  exact path

theorem saved_input {linked : LinkedImage} {s : CPU} {packet : ByteList} {nodeId : NodeId}
    (entry : Entry linked s packet nodeId) :
    EncodedByteList (saveMemory s) (s.reg 10) packet :=
  entry.packetEncoding.preserved entry.packetLayout (Nat.le_refl _) entry.packetAccess.valid
    (fun p inside => saveMemory_shared entry p (.inl inside))

end Discv5.PacketDecode.RISCV64
