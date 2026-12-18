import ImportedProofs.Discv5HandleMessage.ARM64Compare

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : State} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver l code d' b' other}

theorem copy_public {payload dst src n} (same : Comparable c c' plaintext offset)
    (left : Issued initial payload dst src n s)
    (right : Issued other payload dst src n s') :
    Copy.ARM64.PublicEq s s' := by
  refine ⟨?_,
    left.args.ptr.trans right.args.ptr.symm,left.args.src.trans right.args.src.symm,
    left.args.length.trans right.args.length.symm,?_,by rw [left.back,right.back,same.start]⟩
  · rw [left.pc,right.pc,same.start]
  · simp only [left.sp,right.sp,stack,same.ptr]

theorem field_public (same : Comparable c c' plaintext offset)
    (left : Queried initial l fields s)
    (right : Queried other l fields s') :
    Discv5.Requirements.MsgField.ARM64.DisclosedEq s s'
      (OnPong.shape (table fields)) (OnPong.shape (table fields)) := by
  have baseEq := left.args.table.trans right.args.table.symm
  have idx := left.args.index.trans right.args.index.symm
  refine ⟨⟨?_,left.args.header.trans right.args.header.symm,baseEq,idx,
    by rw [left.back,right.back,same.start],rfl⟩,?_⟩
  · rw [left.pc,right.pc,same.start]
  · unfold Discv5.Requirements.MsgField.ARM64.referenceResult
    rw [baseEq,idx]

theorem parse_public {ys zs} (same : Comparable c c' plaintext offset)
    (left : ParseAudit c body s ys t) (right : ParseAudit c' body s' zs t') :
    ys = zs := by
  obtain ⟨size,en,first,_⟩ := left
  obtain ⟨size',en',second,_⟩ := right
  rw [← same.placement,← same.authority] at en' second
  have keep : Crypto.Baseline.Preserves (c.pl.footprint (decoder l body size).call)
      (fun _ bytes => bytes) := fun _ _ _ _ => rfl
  exact (links.decode.publicTrace (decoder l body size) (decoder l body size') _ _ _ _ _ _ _ _ _ _
    en en' ⟨rfl,rfl,rfl,rfl,rfl⟩ keep keep first second).1

end Discv5.HandleMessage.ARM64
