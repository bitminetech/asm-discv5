import ImportedProofs.Discv5RequestsResend.Plan
import ImportedProofs.Discv5RequestDispatch.Edit

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open SendMessage (Within offset_within)
open Crypto.Baseline (Region Address)

def field (l : Layout) (j : Fin 32) (off : Nat) :=
  SendMessage.Layout.atOffset (record l j.val) off 32

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory} {j k : Fin 32} {off : Nat}

theorem field_in (v : l.Valid i) (j : Fin 32) (bound : off+32 ≤ 104) :
    Within (field l j off) (record l j.val) :=
  offset_within (record_inside v j.isLt).1 (by change off+32 ≤ 152; omega) (by decide)

theorem field_valid (v : l.Valid i) (j : Fin 32) (bound : off+32 ≤ 104) :
    (native (field l j off)).Valid := (field_in v j bound).1

theorem field_fixed (g : Space l i code) (h : Reply.CallFrame l code m n) (j : Fin 32)
    (bound : off+32 ≤ 104) :
    ∀ d < 32, bytes n (field l j off).base d = bytes m (field l j off).base d :=
  fun d hd => ((call_stable g h).state.inside
    ((field_in g.valid j bound).trans (record_inside g.valid j.isLt))).octet d hd

def pair (m : Memory) (l : Layout) (j k : Fin 32) (off : Nat) :=
  compare m (field l j off).base (field l k off).base

theorem pair_fixed (g : Space l i code) (h : Reply.CallFrame l code m n) (j k : Fin 32)
    (bound : off+32 ≤ 104) : pair n l j k off = pair m l j k off :=
  compare_stable (field_fixed g h j bound) (field_fixed g h k bound)

theorem identity (m : Memory) (l : Layout) (j k : Fin 32) :
    pair m l j k 0 = compare m (record l j.val).base (record l k.val).base := by
  simp only [pair,field,SendMessage.Layout.atOffset,BitVec.add_zero]

theorem endpoint (m : Memory) (l : Layout) (j k : Fin 32) :
    pair m l j k 72 = compare m ((record l j.val).base+72) ((record l k.val).base+72) := rfl

end Discv5.RequestsResend
