import ImportedProofs.Discv5HandleMessage.RISCV64Compare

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
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver p base l code d' b' other}

theorem copy_public {payload dst src n} (same : Comparable c c' plaintext offset)
    (left : Issued base initial payload dst src n s)
    (right : Issued base other payload dst src n s') :
    Copy.RISCV64.SamePublic s s' := by
  refine ⟨left.args.ptr.trans right.args.ptr.symm,left.args.src.trans right.args.src.symm,
    left.args.length.trans right.args.length.symm,?_,left.back.trans right.back.symm⟩
  · simp only [left.sp,right.sp,stack,same.ptr]

theorem field_public
    (left : Queried p base initial l fields s)
    (right : Queried p base other l fields s') :
    Discv5.Requirements.MsgField.RISCV64.DisclosedEq (view p s) (view p s') s s'
      (OnPong.shape (table fields)) (OnPong.shape (table fields)) := by
  have baseEq := left.args.table.trans right.args.table.symm
  have idx := left.args.index.trans right.args.index.symm
  refine ⟨⟨?_,left.args.header.trans right.args.header.symm,baseEq,idx,
    left.back.trans right.back.symm,rfl⟩,?_⟩
  · exact Option.some.inj (left.args.pcReg.symm.trans (left.pc.trans (right.pc.symm.trans right.args.pcReg)))
  · unfold Discv5.Requirements.MsgField.RISCV64.referenceResult
    rw [baseEq,idx]

open RLPDecode.RISCV64User (BatchLocalPath)

theorem parser_lengths {layout ram v w peers ys ops}
    (path : BatchLocalPath layout ram s v peers ys ops t w) :
    ys.length = ops.length := by
  induction path with
  | nil => rfl
  | cons _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem parse_public {ys zs} (same : Comparable c c' plaintext offset)
    (left : ParseAudit c body s ys t) (right : ParseAudit c' body s' zs t') :
    ∃ ops, ops = parseTrace c.pl l body ∧ ops = parseTrace c'.pl l body ∧
      ys.length = ops.length ∧ zs.length = ops.length ∧
      (∃ v, BatchLocalPath c.layout c.ram s (c.cpu s) c.peers ys ops t v) ∧
      (∃ w, BatchLocalPath c'.layout c'.ram s' (c'.cpu s') c'.peers zs ops t' w) := by
  obtain ⟨_,_,v,first,_⟩ := left
  obtain ⟨_,_,w,second,_⟩ := right
  rw [← same.placement] at second
  exact ⟨_,rfl,by rw [same.placement],parser_lengths first,parser_lengths second,
    ⟨v,first⟩,⟨w,second⟩⟩

end Discv5.HandleMessage.RISCV64
