import Proofs.Discv5ENRTextDecodeRISCV64Epilogue
import Proofs.Discv5ENRTextDecodeRISCV64Stream

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

def writeWordBytes (mem : Std.ExtHashMap Nat (BitVec 8)) (physical value : Address) :=
  (List.range 8).foldl
    (fun m i => m.insert (physical + BitVec.ofNat 64 i).toNat
      ((value >>> (8 * i)).setWidth 8)) mem

def writeDescriptor (p : Placement) (mem : Std.ExtHashMap Nat (BitVec 8)) (output count : Address) :=
  writeWordBytes (writeWordBytes mem (p.physical (output+8#64)) 24) (p.physical (output+16#64)) count

theorem publication_memory (p : Placement) (s : Machine) (base output endPointer : Address) :
    (metadataPublished p s base output endPointer).mem =
      writeDescriptor p s.mem output (endPointer-(output+24#64)) := by
  let a := metadataOffsetWritten p s base output
  let b := metadataStart p s base output
  let c := metadataCount p s base output endPointer
  let d := metadataCountWritten p s base output endPointer
  have last : (metadataPublished p s base output endPointer).mem = d.mem :=
    linear_memory d .x10 0 (base+326#64)
  have sub : c.mem = b.mem := linear_memory b .x5 (endPointer-(output+24#64)) (base+320#64)
  have address : b.mem = a.mem := linear_memory a .x5 (output+24#64) (base+316#64)
  have literal : (metadataOffset s base).mem = s.mem := linear_memory s .x5 24 (base+308#64)
  have first : a.mem = writeWordBytes (metadataOffset s base).mem (p.physical (output+8#64)) 24 := rfl
  have second : d.mem = writeWordBytes c.mem (p.physical (output+16#64)) (endPointer-(output+24#64)) := rfl
  rw [last,second,sub,address,first,literal]
  rfl

theorem publication_status (p : Placement) (s : Machine) (base output endPointer : Address) :
    (metadataPublished p s base output endPointer).regs.get? .x10 = some 0 :=
  linear_get_same (metadataCountWritten p s base output endPointer) .x10 0 (base+326#64) (by decide)

theorem decode_success_suffix {p : Placement} {initial s : Machine} {base remaining text output link : Address}
    {digits : List (BitVec 6)}
    (streamGrant : DecodeStreamGrant p base s remaining text 0 (output+24#64) 0 digits)
    (publishGrant : ∀ t steps, RunsFor base steps s t → t.regs.get? .PC = some (base+306#64) →
      GPR.x20.get t = some (output+24#64 + BitVec.ofNat 64 (groups digits).length) →
      PublishGrant p t base output (output+24#64 + BitVec.ofNat 64 (groups digits).length))
    (returnGrant : ∀ t steps, RunsFor base steps s t → t.regs.get? .PC = some (base+306#64) →
      GPR.x20.get t = some (output+24#64 + BitVec.ofNat 64 (groups digits).length) →
      t.mem = writeDecoded p s.mem (output+24#64) (groups digits) →
      ReturnGrant p initial (metadataPublished p t base output
        (output+24#64 + BitVec.ofNat 64 (groups digits).length)) base link) :
    ∃ steps ≤ 27 * digits.length + 22, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer initial) ∧
      final.regs.get? .x10 = some 0 ∧
      final.mem = writeDescriptor p (writeDecoded p s.mem (output+24#64) (groups digits))
        output (BitVec.ofNat 64 (groups digits).length) ∧ SavedPreserved initial final := by
  obtain ⟨steps,bound,bodyEnd,body,atPC,mem,out,_,_⟩ := decode_group_memory streamGrant
  let last := output+24#64 + BitVec.ofNat 64 (groups digits).length
  let published := metadataPublished p bodyEnd base output last
  have pub := metadata_publish (publishGrant bodyEnd steps body atPC out)
  have retGrant := returnGrant bodyEnd steps body atPC out mem
  have returns := call_epilogue retGrant
  have memory := publication_memory p bodyEnd base output last
  have exactCount : last-(output+24#64) = BitVec.ofNat 64 (groups digits).length := by
    unfold last
    rw [BitVec.add_comm (output+24#64),BitVec.add_sub_cancel]
  rw [mem,exactCount] at memory
  have status : published.regs.get? .x10 = some 0 := publication_status _ _ _ _ _
  exact ⟨steps+6+15,by omega,_,body.trans (pub.trans returns.1),
    returns.2.1,returns.2.2.1,returns.2.2.2.1.trans status,returns.2.2.2.2.trans memory,
    fun i fit => returned_saved i fit (retGrant.knownSaved i fit)⟩

end Discv5.ENRTextDecode.RISCV64
