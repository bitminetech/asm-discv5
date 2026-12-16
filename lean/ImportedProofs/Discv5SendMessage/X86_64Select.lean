import ImportedProofs.Discv5SendMessage.X86_64Located
import Proofs.Discv5SendMessageX86_64Branch

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

variable {prior : Cpu} {r : Arm64.Memory}

def lookupPC (i : Input) : Site := if (selected i).isSome then 28 else 46

theorem lookup_pc (v : l.Valid i) :
    sessionTarget (chosen l i) = lookupPC i := by
  unfold sessionTarget lookupPC
  have branch : chosen l i = 0#64 ↔ selected i = none := SendMessage.session_branch v
  cases found : selected i with
  | none => rw [if_neg (not_not.mpr (branch.mpr found))]; rfl
  | some k =>
    rw [if_pos (fun h => by rw [branch,found] at h; contradiction)]
    rfl

def selectSlot (base : Address) (s : Cpu) :=
  sessionBranch base (saveSlot base s)

theorem select_slot {initial : Cpu} (entry : SaveEntry initial)
    (loaded : ImageLoaded initial.rip s.mem) (canon : canonical (sitePC initial.rip 46) = true)
    (v : l.Valid i) (resume : Resumed l prior s initial.rip 25)
    (value : s.regs.rax = chosen l i)
    (front : Front l i r (byteView s.mem)) :
    let t := selectSlot initial.rip s
    Replay initial.rip (continuation initial) s
      (event initial.rip 25 :: sessionBranchTrace initial.rip) t ∧
      Cursor initial (lookupPC i) t ∧ Live t l ∧
      t.regs.r12 = chosen l i ∧ Front l i r (byteView t.mem) := by
  have cursor : Cursor initial 25 s := ⟨resume.pc,resume.running,loaded⟩
  obtain ⟨first,pc⟩ := save_slot entry cursor
  obtain ⟨last,dest⟩ := session_branch entry pc canon
  have slot : (saveSlot initial.rip s).regs.r12 = chosen l i := value
  rw [slot,lookup_pc v] at dest
  exact ⟨first.append last,dest,⟨resume.live.work,resume.live.peer,resume.live.endpoint,
    resume.live.state,resume.live.head,resume.live.sp⟩,slot,front⟩

end Discv5.SendMessage.X86_64
