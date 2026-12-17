import ImportedProofs.Discv5RequestsResend.ARM64Pins
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

theorem Start.head (o : Start l i a code initial) :
    Searching l a code initial 0 (sitePC initial.pc 16) (boot initial l) := by
  have sp := (setup_cursor initial).2.1
  refine ⟨rfl,?_,o.work,rfl,rfl,o.entry.running,fun _ _ => rfl,o.peer,rfl⟩
  exact sp.trans o.sp

end Discv5.RequestsResend.ARM64
