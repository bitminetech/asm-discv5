import ImportedProofs.Discv5HandleMessage.RISCV64Foundation

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open OnPong.RISCV64 (CopyMapping)
variable {q : Word} {id : ByteArray}

def payloadCall (p : Placement) (base : Address) (l : Layout) (s : Machine)
    (body : ByteArray) (offset : Nat) (tag : UInt8) :=
  moveCall base 37 (fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) (beginState base l (body.size+1) offset tag s))

theorem Station.payloadSpace (here : Station p base l code initial s) (h : Origin p base l code d initial plaintext offset)
    (mapping : CopyMapping p (childPC base .copy) (payloadCall p base l s body offset tag) code) :
    CopySpace p base l code (payloadCall p base l s body offset tag) := by
  refine ⟨h.free,⟨_,?_,h.aligned⟩,mapping,h.unique⟩
  simp (disch := decide) only [payloadCall,moveCall,called,read_put_other,fillState,bodyLengthState,
    bodyCapacityState,bodyOffsetState,capacityState,offsetValueState,copyBodyArgsState,
    stored_reg,beginState,tagState,bodyState,messageTagState,payloadBaseState,
    payloadOffsetState,headState,shortBodyState,branchState,countState,plainState,advance_other,here.stack]

noncomputable def identifierCall (p : Placement) (base : Address) (l : Layout) (s : Machine)
    (q : Word) (id : ByteArray) :=
  moveCall base 75 (addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) (blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s))

theorem Station.identifierSpace (here : Station p base l code initial s) (h : Origin p base l code d initial plaintext offset)
    (mapping : CopyMapping p (childPC base .copy) (identifierCall p base l s q id) code) :
    CopySpace p base l code (identifierCall p base l s q id) := by
  refine ⟨h.free,⟨_,?_,h.aligned⟩,mapping,h.unique⟩
  simp (disch := decide) only [identifierCall,moveCall,called,read_put_other,addressState,idDestState,
    idOffsetState,copyIdArgsState,blank_gpr,advance_other,here.stack]

end Discv5.HandleMessage.RISCV64
