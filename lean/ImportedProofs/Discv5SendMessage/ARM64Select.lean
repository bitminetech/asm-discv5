import ImportedProofs.Discv5SendMessage.ARM64Located
import Proofs.Discv5SendMessageARM64Branch

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

variable {prior : State} {r : Arm64.Memory}

def lookupPC (i : Input) : Site := if (selected i).isSome then 29 else 47

theorem lookup_pc (v : l.Valid i) :
    sessionTarget (chosen l i) = lookupPC i := by
  unfold sessionTarget lookupPC
  have branch : chosen l i = 0#64 ↔ selected i = none := SendMessage.session_branch v
  cases found : selected i with
  | none => rw [if_neg (not_not.mpr (branch.mpr found))]; rfl
  | some k =>
    rw [if_pos (fun h => by rw [branch,found] at h; contradiction)]
    rfl

def selectSlot (base : Address) (s : State) :=
  sessionBranch base (saveSlot base s)

theorem select_slot {initial : State} (entry : SaveEntry initial)
    (loaded : ImageLoaded initial.pc s.mem)
    (v : l.Valid i) (resume : Resumed l prior s initial.pc 27)
    (value : s.readReg64 .x0 = chosen l i)
    (front : Front l i r s.mem) :
    let t := selectSlot initial.pc s
    Replay initial.pc (continuation initial) s
      (mark initial.pc 27 :: sessionBranchTrace initial.pc) t ∧
      Cursor initial (lookupPC i) t ∧ Live t l ∧
      t.readReg64 (.gpr 21#5) = chosen l i ∧ Front l i r t.mem := by
  have cursor : Cursor initial 27 s := ⟨resume.pc,resume.running,loaded⟩
  obtain ⟨first,pc⟩ := save_slot entry cursor
  obtain ⟨last,dest⟩ := session_branch entry pc
  have slot : (saveSlot initial.pc s).readReg64 (.gpr 21#5) = chosen l i := value
  rw [slot,lookup_pc v] at dest
  exact ⟨first.append last,dest,⟨resume.live.work,resume.live.peer,resume.live.endpoint,
    resume.live.state,resume.live.head,resume.live.sp⟩,slot,front⟩

end Discv5.SendMessage.ARM64
