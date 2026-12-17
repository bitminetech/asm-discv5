import ImportedProofs.Discv5RequestEnd.X86_64RemoveEntry
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem apply_eviction (o : Start l i book d code initial) (xs : List Reference.NodeRemove.Store)
    (m : Mem) (ok : ∀ w ∈ xs, Permitted l i w) :
    Applied l code (byteView m) (byteView (xs.foldl Model.NodeRemove.X86_64.applyStore m)) xs := by
  induction xs generalizing m with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons w xs ih =>
    have next := ih (Model.NodeRemove.X86_64.applyStore m w) (fun z hz => ok z (.tail _ hz))
    refine Applied.append (xs := [w]) ?_ next
    cases ok w (.head _) with
    | @byte q v area =>
      apply Applied.octet o.space area
      have h := RequestDispatch.X86_64.store1 (l := l) (code := reserve l code) m q (v.zeroExtend 64)
      have eq : m.writeSize .b q (Value.trunc .b (v.zeroExtend 64)) = m.write q v := by
        simp [Mem.writeSize,Mem.writeN,Value.trunc,BitVec.zeroExtend]
        rw [show v &&& Size.b.mask.setWidth 8 = v from (by decide +kernel : ∀ b : BitVec 8, b &&& Size.b.mask.setWidth 8 = b) v]
      rw [eq] at h
      exact h
    | @word a v small area =>
      apply Applied.word o.space area
      exact RequestDispatch.X86_64.store8 m _ v

end Discv5.RequestEnd.X86_64
