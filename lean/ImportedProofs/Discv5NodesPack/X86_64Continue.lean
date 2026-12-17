import ImportedProofs.Discv5NodesPack.Choice
import ImportedProofs.Discv5NodesPack.X86_64Increment

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

variable {rec : Record} {ok : Bool}

theorem Group.continue_step (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 20 s)
    (choice : Choice r k rec ok) (len : s.regs.rdx = rec.size) :
    ∃ t, Replay initial.rip (continuation initial) s (continueTrace initial ok) t ∧
      Inv l code initial flag (following r i n k ok) t ∧ Unchanged l (byteView s.mem) (byteView t.mem) := by
  obtain ⟨path,next,added⟩ := Group.measure o w len
  cases ok with
  | false =>
    obtain ⟨large,rfl⟩ := choice.stop rfl
    rw [limitTarget,if_pos large] at next
    refine ⟨_,?_,next,fun _ _ => rfl⟩
    rw [continueTrace,if_neg (by decide),List.append_nil]
    exact path
  | true =>
    obtain ⟨fits,eq⟩ := choice.pass rfl
    have dest : limitTarget (bytes r k + rec.size) = 23 := if_neg (Nat.not_lt_of_le fits)
    rw [dest] at next
    have value : (checked initial.rip (bytes r k + rec.size) s).regs.rdx = bytes r (k+1) :=
      added.trans eq
    obtain ⟨tail,last,same⟩ := Group.advance o next value
    exact ⟨_,path.append tail,last,same⟩

end Discv5.NodesPack.X86_64
