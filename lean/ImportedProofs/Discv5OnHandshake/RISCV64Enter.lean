import ImportedProofs.Discv5OnHandshake.RISCV64Start
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open Discv5.Bucket.RISCV64 (pushState)
open PacketEncode.RISCV64 (ramView view_word)

def entryTrace (base : Word) (l : Layout) (s : Machine) :=
  beginTrace base s ++ (workTrace base ++ readStateTrace base l.scratch.base)

def entryState (p : Placement) (base : Word) (l : Layout) (s : Machine) :=
  readStateState base l.state (workState base l.scratch.base (pushState p s base 13))

theorem enter_handshake {p : Placement} {base : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .riscv64) (origin : stackPointer s = l.sp)
    (entry : SaveEntry p s base)
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (unique : ∀ q, PacketData l q → ∀ b, l.stack.Contains b → p.physical q = p.physical b → q = b)
    (data : ChallengeView l i (ramView p s))
    (region : ∀ t, Kept (pushState p s base 13) t → t.mem = (pushState p s base 13).mem →
      Ready p t base (link s))
    (read : ∀ t, Kept (pushState p s base 13) t → t.mem = (pushState p s base 13).mem →
      WordRead p t (l.scratch.base+8)) :
    let t := entryState p base l s
    BodyReplay base (link s) s (entryTrace base l s) t ∧
    t.regs.get? .PC = some (sitePC base (entrySite .probe)) ∧
    t.regs.get? .x2 = some (resumeSP l) ∧ Intact l (ramView p s) (ramView p t) ∧
    ∃ q, q.work = l.scratch.base ∧ q.state = l.state ∧ Before q t .probe := by
  obtain ⟨path,pc,sp,work,same⟩ := begin_handshake v arch origin entry arg unique
  obtain ⟨a,ka⟩ := work_run region pc work
  have word := ((same.scratch v).word 8 (by have := v.room; omega)).trans data.state
  rw [view_word] at word
  obtain ⟨b,_⟩ := readState_run (word := l.state) (v26 := l.scratch.base)
    (fun t k mem => region t (ka.trans k) mem) (read_put _ _ _) (advance_here _ _ _ _ (by decide))
    (fun t k mem => read t (ka.trans k) mem) word
  obtain ⟨slot,r9⟩ := entry.saved 2 (by decide)
  obtain ⟨key,r18⟩ := entry.saved 3 (by decide)
  obtain ⟨flag,r21⟩ := entry.saved 6 (by decide)
  refine ⟨path.append (a.append b),read_put _ _ _,?_,same,
    ⟨l.scratch.base,l.state,slot,key,flag⟩,rfl,rfl,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [entryState,readStateState,workState,advance_other,advance_here]
  · exact sp
  · exact (push_preserves _ _ _ _ (by decide) (by decide) (by decide) _).trans r9
  · exact (push_preserves _ _ _ _ (by decide) (by decide) (by decide) _).trans r18
  · exact (push_preserves _ _ _ _ (by decide) (by decide) (by decide) _).trans r21
  · exact work

end Discv5.OnHandshake.RISCV64
