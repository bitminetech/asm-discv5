import ImportedProofs.Discv5NodesPack.Choice
import ImportedProofs.Discv5NodesPack.RISCV64Increment

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

variable {rec : Record} {ok : Bool}

theorem Group.continue_step (w : Group p base l code initial flag r i k n 31 s)
    (choice : Choice r k rec ok) (len : s.regs.get? .x11 = some (rec.size))
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) :
    ∃ t, BodyReplay base (link initial) s (continueTrace base ok) t ∧
      Inv p base l code initial flag (following r i n k ok) t ∧ Unchanged l (ramView p s) (ramView p t) := by
  obtain ⟨path,next,added,kept⟩ := Group.measure w len g
  cases ok with
  | false =>
    obtain ⟨large,rfl⟩ := choice.stop rfl
    rw [limitTarget,if_pos large] at next
    refine ⟨_,?_,next,fun _ _ => rfl⟩
    rw [continueTrace,if_neg (by decide),List.append_nil]
    exact path
  | true =>
    obtain ⟨fits,eq⟩ := choice.pass rfl
    have dest : limitTarget (bytes r k + rec.size) = 34 := if_neg (Nat.not_lt_of_le fits)
    rw [dest] at next
    have value : (checked base (bytes r k + rec.size) s).regs.get? .x5 = some (bytes r (k+1)) :=
      added.trans (congrArg some eq)
    obtain ⟨tail,last,same⟩ := Group.advance next value (fun t h mt => g t (kept.trans h) mt)
    exact ⟨_,path.append tail,last,same⟩

end Discv5.NodesPack.RISCV64
