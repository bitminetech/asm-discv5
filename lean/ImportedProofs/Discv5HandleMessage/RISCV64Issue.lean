import ImportedProofs.Discv5HandleMessage.SourceFacts
import ImportedProofs.Discv5HandleMessage.RISCV64Recovery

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

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {outcome : Decision} {fields : List Item} {rs : Array Record}

open OnPong.RISCV64 (CopyArgs Returned)

structure Issued (base : Address) (initial : Machine) (payload : Bool) (dst src : Word) (n : Nat) (s : Machine) : Prop where
  args : CopyArgs dst src n s
  pc : s.regs.get? .PC = some (childPC base .copy)
  sp : s.regs.get? .x2 = some (stack initial).base
  back : link s = sitePC base (if payload then 37 else 75)

structure Queried (p : Placement) (base : Address) (initial : Machine) (l : Layout) (fields : List Item) (s : Machine) : Prop where
  args : FieldArgs p l (table fields) 0 s
  pc : s.regs.get? .PC = some (childPC base .msg_field)
  back : Discv5.Model.MsgField.RISCV64.link s = sitePC base 57

theorem queried (here : Station p base l code initial s) (o : Origin p base l code d initial plaintext offset)
    (data : Table l (ramView p s) rs body) (root : itemAt rs body 0 = .list fields) :
    Queried p base initial l fields (lookupState base l s) := by
  have args := lookup_args base here.stack o.aligned data root
  refine ⟨args,read_put _ _ _,?_⟩
  simp (disch := decide) only [Model.MsgField.RISCV64.link,lookupState,called,read_put_other,read_put,Option.getD_some]

theorem payload_issued (post : Station p base l code initial t)
    (pc : t.regs.get? .PC = some (sitePC base 37))
    (ret : Returned (payloadCall p base l s body offset tag) t)
    (small : body.size ≤ 1279) :
    Issued base initial true ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall p base l s body offset tag) := by
  have args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (payloadCall p base l s body offset tag) :=
    body_args (p := p) base l _ small offset
  exact ⟨args,read_put _ _ _,ret.sp.symm.trans post.stack,Option.some.inj (ret.pc.symm.trans pc)⟩

theorem identifier_issued {q : Word} (post : Station p base l code initial t)
    (pc : t.regs.get? .PC = some (sitePC base 75))
    (ret : Returned (identifierCall p base l s q id) t)
    (small : id.size ≤ 8) :
    Issued base initial false (l.scratch.base+64) (OnPong.addr l (ramView p s) q) id.size (identifierCall p base l s q id) := by
  have args : CopyArgs (l.scratch.base+64) (OnPong.addr l (ramView p s) q) id.size (identifierCall p base l s q id) :=
    id_args base l _ id.size small _
  exact ⟨args,read_put _ _ _,ret.sp.symm.trans post.stack,Option.some.inj (ret.pc.symm.trans pc)⟩

end Discv5.HandleMessage.RISCV64
