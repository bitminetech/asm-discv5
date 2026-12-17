import ImportedProofs.Discv5NodesPack.Choice
import ImportedProofs.Discv5NodesPack.ARM64Increment

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

variable {rec : Record} {ok : Bool}

theorem Group.continue_step (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 22 s)
    (choice : Choice r k rec ok) (len : s.readReg64 (.gpr 1) = rec.size)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (continueTrace initial ok) t ∧
      Inv l code initial flag (following r i n k ok) t ∧ Unchanged l s.mem t.mem := by
  obtain ⟨path,next,added⟩ := Group.measure o w len g
  cases ok with
  | false =>
    obtain ⟨large,rfl⟩ := choice.stop rfl
    rw [limitTarget,if_pos large] at next
    refine ⟨_,?_,next,fun _ _ => rfl⟩
    rw [continueTrace,if_neg (by decide),List.append_nil]
    exact path
  | true =>
    obtain ⟨fits,eq⟩ := choice.pass rfl
    have dest : limitTarget (bytes r k + rec.size) = 25 := if_neg (Nat.not_lt_of_le fits)
    rw [dest] at next
    have value : (checked initial.pc (bytes r k + rec.size) s).readReg64 (.gpr 9) = bytes r (k+1) :=
      added.trans eq
    obtain ⟨tail,last,same⟩ := Group.advance o next value g
    exact ⟨_,path.append tail,last,same⟩

end Discv5.NodesPack.ARM64
