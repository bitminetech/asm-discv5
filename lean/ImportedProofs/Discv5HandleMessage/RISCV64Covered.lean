import ImportedProofs.Discv5HandleMessage.RISCV64Shield
import ImportedProofs.Discv5HandleMessage.RISCV64Resume

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 340000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t : Machine}
  {dst src : Word} {n : Nat} {k : SiteIndex}

theorem transfer_frame {xs : List Copy.RISCV64.Access}
    (free : ∀ q, code q → ¬l.scratch.Contains q)
    (ranges : Ranges l dst src n)
    (path : Transferred p base l code dst src n (moveCall base k s) t xs) :
    Shield code (ramView p s) (ramView p t) ∧ fixedRegs t = fixedRegs s := by
  have stable := Shield.transfer free ranges path.2.2.2.2.1
  have fixed := path.2.2.2.1.fixed
  refine ⟨stable,fixed.trans ?_⟩
  apply Prod.ext <;> simp (disch := decide) only [fixedRegs,moveCall,called,read_put_other]

theorem body_frame_setup (body : ByteArray) (offset : Nat) (tag : UInt8)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (unique : Reply.RISCV64.Unique p l code)
    (length : OnPong.RISCV64.Contiguous p ((encodedArea l).base+16#64))
    (cap : OnPong.RISCV64.Contiguous p (encodedArea l).base)
    (off : OnPong.RISCV64.Contiguous p ((encodedArea l).base+8#64)) :
    let b := beginState base l (body.size+1) offset tag s
    let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) b
    Shield code (ramView p s) (ramView p u) ∧ fixedRegs u = fixedRegs s := by
  let b := beginState base l (body.size+1) offset tag s
  let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) b
  have safe := fill_shield (base := base) (s := b) v free unique (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) length cap off
  refine ⟨safe,?_⟩
  apply Prod.ext <;> simp (disch := decide) only [fixedRegs,fillState,bodyLengthState,
    bodyCapacityState,bodyOffsetState,capacityState,offsetValueState,copyBodyArgsState,
    stored_reg,beginState,tagState,bodyState,messageTagState,payloadBaseState,
    payloadOffsetState,headState,shortBodyState,branchState,countState,plainState,read_put_other,advance_other]

theorem id_frame_setup (id : ByteArray) (q : Word)
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (unique : Reply.RISCV64.Unique p l code)
    (high : OnPong.RISCV64.Contiguous p (l.scratch.base+72#64))
    (low : OnPong.RISCV64.Contiguous p (l.scratch.base+64#64)) :
    let b := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
    let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) b
    Shield code (ramView p s) (ramView p u) ∧ fixedRegs u = fixedRegs s := by
  let b := blankState p base l.scratch.base (BitVec.ofNat 64 id.size) s
  let u := addressState base l.scratch.base (BitVec.ofNat 64 id.size) (OnPong.start (ramView p s) q) b
  have safe := blank_shield (base := base) (s := s) v free unique (BitVec.ofNat 64 id.size) high low
  refine ⟨safe,?_⟩
  apply Prod.ext <;> simp (disch := decide) only [fixedRegs,addressState,idDestState,
    idOffsetState,copyIdArgsState,blank_gpr,advance_other]

end Discv5.HandleMessage.RISCV64
