import ImportedProofs.Discv5HandleMessage.X86_64Ledger

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}

variable {c : Driver auth l code d b initial}

structure Block (c : Driver auth l code d b initial) (ops : List (Part Access))
    (s : Cpu) (es : List Event) (t : Cpu) : Prop where
  fixed : Fixed (Step c) ops s es t
  audited : Chain (Audit c) ops s es t

theorem Block.append {ops more es fs} (left : Block c ops s es t)
    (right : Block c more t fs u) : Block c (ops ++ more) s (es ++ fs) u :=
  ⟨left.fixed.append right.fixed,left.audited.append right.audited⟩

theorem Block.native {ops} (path : Replay initial.rip (continuation initial) s ops t) :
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
    (progress : Transferred (copyGrants auth) l code dst src n s t ys) :
    Block c [.copy payload dst src n] s [.copy ys] t := by
  refine ⟨Fixed.single (.copy progress.2.1) ?_,.single (.copy issued ranges limit progress)⟩
  intro event v other
  cases other with
  | copy alt =>
    obtain ⟨rfl,rfl⟩ := copy_unique alt progress.2.1
    exact ⟨rfl,rfl⟩

theorem Block.field {ys} (fields : List Item)
    (query : Queried initial l fields s)
    (entry : Discv5.Requirements.MsgField.X86_64.Entry (OnPong.X86_64.fieldAuthority auth) s (OnPong.shape (table fields)))
    (child : Discv5.Requirements.MsgField.X86_64.Completed s t ys)
    (limit : ys.length ≤ Discv5.Requirements.MsgField.X86_64.bound)
    (ret : OnPong.X86_64.Returned s t) :
    Block c [.field fields] s [.field ys] t := by
  refine ⟨Fixed.single (.field child) ?_,.single (.field fields query entry child limit ret)⟩
  intro event v other
  cases other with
  | field alt =>
    obtain ⟨rfl,rfl⟩ := Discv5.Requirements.MsgField.X86_64.field_unique entry alt child
    exact ⟨rfl,rfl⟩

theorem Block.decoder {ys} (progress : ParseAudit c body s ys t) :
    Block c [.decode body] s [.decoder ys] t := by
  have raw : RLPDecode.X86.target.run c.pl c.access (fun _ bytes => bytes)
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

end Discv5.HandleMessage.X86_64
