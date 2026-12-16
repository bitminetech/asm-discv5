import ImportedProofs.Discv5SendMessage.RISCV64Located
import Proofs.Discv5SendMessageRISCV64Branch

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

variable {prior : Machine} {r : Arm64.Memory}

def lookupPC (i : Input) : SiteIndex := if (selected i).isSome then 34 else 53

theorem lookup_pc (v : l.Valid i) :
    sessionTarget (chosen l i) = lookupPC i := by
  unfold sessionTarget lookupPC
  have branch : chosen l i = 0#64 ↔ selected i = none := SendMessage.session_branch v
  cases found : selected i with
  | none => rw [if_neg (not_not.mpr (branch.mpr found))]; rfl
  | some k =>
    rw [if_pos (fun h => by rw [branch,found] at h; contradiction)]
    rfl

def selectSlot (base : Address) (l : Layout) (i : Input) (s : Machine) :=
  sessionBranch base (chosen l i) (saveSlot base (chosen l i) s)

theorem select_slot {base stop : Address} (ready : Ready p s base stop)
    (branch : let u := saveSlot base (chosen l i) s
      ∀ t, Kept u t → t.mem = u.mem → Ready p t base stop)
    (v : l.Valid i) (resume : Resumed l prior s base 32)
    (value : s.regs.get? .x10 = some (chosen l i))
    (front : Front l i r (ramView p s)) :
    let t := selectSlot base l i s
    BodyReplay base stop s
      (mark base 32 :: sessionBranchTrace base) t ∧
      t.regs.get? .PC = some (sitePC base (lookupPC i)) ∧ Live t l ∧
      t.regs.get? .x19 = some (chosen l i) ∧ Front l i r (ramView p t) := by
  obtain ⟨first,_,pc,reg⟩ := save_slot ready resume.pc value
  obtain ⟨last,_,dest⟩ := session_branch branch pc reg
  rw [lookup_pc v] at dest
  refine ⟨first.append last,dest,?_,?_,front⟩
  · unfold selectSlot sessionBranch branchState saveSlot
    constructor
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact resume.live.work
    · exact resume.live.peer
    · exact resume.live.endpoint
    · exact resume.live.state
    · exact resume.live.head
    · exact resume.live.sp
  · unfold selectSlot sessionBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact reg

end Discv5.SendMessage.RISCV64
