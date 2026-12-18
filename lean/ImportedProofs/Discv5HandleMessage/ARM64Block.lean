import ImportedProofs.Discv5HandleMessage.ARM64Ledger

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

variable {c : Driver l code d b initial}

structure Block (c : Driver l code d b initial) (ops : List (Part Access))
    (s : State) (es : List Event) (t : State) : Prop where
  fixed : Fixed (Step c) ops s es t
  audited : Chain (Audit c) ops s es t

theorem Block.append {ops more es fs} (left : Block c ops s es t)
    (right : Block c more t fs u) : Block c (ops ++ more) s (es ++ fs) u :=
  ⟨left.fixed.append right.fixed,left.audited.append right.audited⟩

theorem Block.native {ops} (path : Replay initial.pc (continuation initial) s ops t) :
    Block c [.native ops] s [.native ops] t := by
  refine ⟨Fixed.single (.native path rfl) ?_,.single (.native path)⟩
  intro event v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

theorem Block.copy {dst src n ys payload}
    (issued : Issued initial payload dst src n s)
    (ranges : Ranges l dst src n) (limit : n ≤ 1279)
    (progress : Transferred l code dst src n s t ys) :
    Block c [.copy payload dst src n] s [.copy ys] t := by
  refine ⟨Fixed.single (.copy progress.2.1) ?_,.single (.copy issued ranges limit progress)⟩
  intro event v other
  cases other with
  | copy alt =>
    obtain ⟨rfl,rfl⟩ := copy_unique progress.1 alt progress.2.1
    exact ⟨rfl,rfl⟩

theorem Block.field {ys} (fields : List Item)
    (query : Queried initial l fields s)
    (entry : Discv5.Requirements.MsgField.ARM64.Entry s (OnPong.shape (table fields)))
    (child : Discv5.Requirements.MsgField.ARM64.Completed s t ys)
    (limit : ys.length ≤ Discv5.Requirements.MsgField.ARM64.bound)
    (ret : OnPong.ARM64.Returned s t) :
    Block c [.field fields] s [.field ys] t := by
  refine ⟨Fixed.single (.field child) ?_,.single (.field fields query entry child limit ret)⟩
  intro event v other
  cases other with
  | field alt =>
    obtain ⟨rfl,rfl⟩ := Discv5.Requirements.MsgField.ARM64.field_unique entry alt child
    exact ⟨rfl,rfl⟩

theorem Block.decoder {ys} (progress : ParseAudit c body s ys t) :
    Block c [.decode body] s [.decoder ys] t := by
  have raw : Rlp.ARM64.target.run c.pl c.access (fun _ bytes => bytes)
        (2048 * (1 + body.size)) s = some (t,ys) := by
    obtain ⟨_,_,path,_⟩ := progress
    exact path
  refine ⟨Fixed.single (.decoder raw) ?_,.single (.decoder progress)⟩
  intro event v other
  cases other with
  | decoder alt =>
    have same := Option.some.inj (alt.symm.trans raw)
    cases same
    exact ⟨rfl,rfl⟩

end Discv5.HandleMessage.ARM64
