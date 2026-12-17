import ImportedProofs.Discv5NodesPack.RISCV64Rules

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
variable {c : Driver p l code R I}
variable {K : Input} {c' : Driver p l code R K} {other : Machine}
open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (flag : Word) (c : Driver p l code R I) (d : Driver p l code R K)
    (initial other : Machine) : Prop where
  choices : ∀ n g, (.emit n g) ∈ script flag R →
    SendMessage.PublicChoice (feed I R n) (feed K R n) ∧ (c n).bind = (d n).bind
  stack : stackPointer initial = stackPointer other

theorem local_trace (same : Comparable flag c c' initial other) :
    (startTrace base initial) = (startTrace base other) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]

theorem every_trace (same : Comparable flag c c' initial other)
    (h : Entry base c initial flag) (h' : Entry base c' other flag)
    {es fs t t'} (lrun : Execution base c initial flag es t) (rrun : Execution base c' other flag fs t') :
    es = fs := by
  have a := (h.complete.2 _ _ lrun).1
  have d := (h'.complete.2 _ _ rrun).1
  obtain ⟨opener,closer⟩ := local_trace (base := base) same
  apply a.agree d
  intro op mem s e v s' e' v' first second
  cases first with
  | @body s t part stable =>
    cases second
    cases part <;> simp only [localTrace,opener,closer]
  | @inspect s u v t j rec1 ok ys _ _ left en pc1 back _ run =>
    cases second with
    | @inspect _ u' _ _ _ _ _ ys' _ _ right en' pc2 back' _ run' =>
      have pub : Discv5.Requirements.ResultRecord.RISCV64.PublicEq (view p u) (view p u') u u' := by
        refine ⟨Option.some.inj (left.pc.symm.trans pc1 |>.trans (pc2.symm.trans right.pc)),left.selector.trans right.selector.symm,?_,
          fun _ => ⟨left.work.trans right.work.symm,left.state.trans right.state.symm⟩⟩
        rw [back,back']
      have tr := links.record.publicTrace _ _ _ _ _ _ _ _ en en' pub run run'
      rw [tr]
  | @send s u t n g ys _ en target frame run =>
    cases second with
    | @send _ u' _ _ _ ys' _ en' target' frame' run' =>
      obtain ⟨choices,bind⟩ := same.choices _ _ mem
      have pub : NodesSend.RISCV64.Comparable (c n) (c' n) u u' :=
        ⟨choices,bind,target.trans (target'.symm),
          frame.trans frame'.symm⟩
      have tr := links.send.publicTrace p (childPC base .send) l _ _ g (loan l code) (c n) (c' n) u u' en en' pub _ _ _ _ run run'
      rw [tr]

end Discv5.NodesPack.RISCV64
