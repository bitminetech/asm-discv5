import ImportedProofs.Discv5RequestsResend.X86_64Build
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem Start.away (o : Start l i a code initial)
    {q : Address} {size : Nat}
    (sub : SendMessage.Within (⟨q,size⟩ : Crypto.Baseline.Region) l.stateArea) :
    ∀ z < size, ¬ (callerCode initial).Contains (q+BitVec.ofNat 64 z) := by
  intro z hz hit
  exact (o.space.text _ (o.image _ hit)).2 (.inr (.inl (sub.2 _ (mem_byte sub.1 hz))))

theorem Start.gap (o : Start l i a code initial)
    (j : Fin 32) (off width : Nat) (fit : off+width ≤ 152) (pos : 0 < width) :
    ∀ z < width, ¬ (callerCode initial).Contains
      ((record l j.val).base+BitVec.ofNat 64 off+BitVec.ofNat 64 z) := by
  have r := record_inside o.space.valid j.isLt
  exact o.away ((SendMessage.offset_within r.1 (off := off) (n := width) fit pos).trans r)


end Discv5.RequestsResend.X86_64
