import ImportedProofs.Discv5HandleMessage.RISCV64Ledger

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

variable {c : Driver p base l code d b initial}

structure Block (c : Driver p base l code d b initial) (ops : List (Part Access))
    (s : Machine) (es : List Event) (t : Machine) : Prop where
  fixed : Fixed (Step c) ops s es t
  audited : Chain (Audit c) ops s es t

theorem Block.append {ops more es fs} (left : Block c ops s es t)
    (right : Block c more t fs u) : Block c (ops ++ more) s (es ++ fs) u :=
  ⟨left.fixed.append right.fixed,left.audited.append right.audited⟩

theorem Block.native {ops} (path : BodyReplay base (link initial) s ops t) :
    Block c [.native ops] s [.native ops] t := by
  refine ⟨Fixed.single (.native path rfl) ?_,.single (.native path)⟩
  intro event v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

theorem Block.copy {dst src n ys payload}
    (issued : Issued base initial payload dst src n s)
    (ranges : Ranges l dst src n) (limit : n ≤ 1279)
    (progress : Transferred p base l code dst src n s t ys) :
    Block c [.copy payload dst src n] s [.copy ys] t := by
  refine ⟨Fixed.single (.copy progress.2.1) ?_,.single (.copy issued ranges limit progress)⟩
  intro event v other
  cases other with
  | copy alt =>
    obtain ⟨rfl,rfl⟩ := copy_unique alt progress.2.1
    exact ⟨rfl,rfl⟩

theorem Block.field {ys} (fields : List Item)
    (query : Queried p base initial l fields s)
    (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p s) s (OnPong.shape (table fields)))
    (child : Discv5.Requirements.MsgField.RISCV64.Completed s t ys)
    (limit : ys.length ≤ Discv5.Requirements.MsgField.RISCV64.bound)
    (ret : OnPong.RISCV64.Returned s t) :
    Block c [.field fields] s [.field ys] t := by
  refine ⟨Fixed.single (.field child) ?_,.single (.field fields query entry child limit ret)⟩
  intro event v other
  cases other with
  | field alt =>
    obtain ⟨rfl,rfl⟩ := Discv5.Requirements.MsgField.RISCV64.field_unique entry alt child
    exact ⟨rfl,rfl⟩

theorem Block.decoder {ys} (progress : ParseAudit c body s ys t) :
    Block c [.decode body] s [.decoder ys] t := by
  have raw : NativeParser c.layout c.ram s c.peers ys t := by
    obtain ⟨_,_,_,path,_⟩ := progress
    exact parser_native path
  refine ⟨Fixed.single (.decoder body raw) ?_,.single (.decoder progress)⟩
  intro event v other
  cases other with
  | decoder _ alt =>
    obtain ⟨rfl,rfl⟩ := alt.unique raw
    exact ⟨rfl,rfl⟩

end Discv5.HandleMessage.RISCV64
