import Proofs.Discv5ShellOpenX86_64WindowsCall

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellOpen.Windows
open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.ShellReceive.X86_64.Linux (fetch)

inductive Site where
  | startup | socket | setOption | ioctl | bind | name | setupError | close | socketError | cleanup
  deriving DecidableEq

def Site.index : Site → Slot
  | .startup => 30
  | .socket => 45
  | .setOption => 57
  | .ioctl => 64
  | .bind => 74
  | .name => 81
  | .setupError => 89
  | .close => 92
  | .socketError => 98
  | .cleanup => 100

def Site.op : Site → Operation
  | .startup => .startup
  | .socket => .socket
  | .setOption => .setOption
  | .ioctl => .ioctl
  | .bind => .bind
  | .name => .name
  | .setupError => .lastError
  | .close => .close
  | .socketError => .lastError
  | .cleanup => .cleanup

def Site.after : Site → Slot
  | .startup => 31
  | .socket => 46
  | .setOption => 58
  | .ioctl => 65
  | .bind => 75
  | .name => 82
  | .setupError => 90
  | .close => 93
  | .socketError => 99
  | .cleanup => 101

def Site.delta : Site → Val
  | .startup => 3779
  | .socket => 3723
  | .setOption => 3672
  | .ioctl => 3648
  | .bind => 3627
  | .name => 3607
  | .setupError => 3593
  | .close => 3598
  | .socketError => 3559
  | .cleanup => 3583

def Site.entry (site : Site) (s t : Cpu) :=
  called t (pcAt s.rip site.after) (stub site.op s.rip)

def Site.entered (site : Site) (s t : Cpu) := (site.entry s t).setRip (api s site.op)

theorem Site.facts (site : Site) :
    instruction site.index = ⟨.call (.rel site.delta), 5⟩ ∧
    offsets[site.index.val]! + 5 = offsets[site.after.val]! ∧
    site.index.val + 1 = site.after.val ∧ atSite site.index.val = some site.op ∧
    widths[site.index.val]! = 5 := by
  cases site <;> decide +kernel

theorem Site.branch (site : Site) (base : Val) :
    pcAt base site.after + site.delta = stub site.op base := by
  rw [pcAt, BitVec.add_assoc]
  cases site <;> rfl

theorem Site.called {old} (site : Site) (p : Path ep s c flags t v site.index n log old)
    (e : Entry g ep s) :
    CallFacts ep s t c flags site.index (pcAt s.rip site.after) (stub site.op s.rip) old := by
  have canon := (e.stubGrant site.op _ (show (stubText s.rip site.op).Contains (stub site.op s.rip)
    from ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (of_decide_eq_true rfl)⟩)).2.1
  exact p.call e _ _ site.delta site.facts.1 (by rw [← p.pc]; exact p.stride site.after 5 site.facts.2.1)
    (site.branch _) canon site.facts.2.2.2.2 (by cases site <;> rfl) (by cases site <;> rfl)

theorem fetch_stub (e : Entry g ep s) (fr : Frame s t) (op : Operation)
    (pc : t.rip = stub op s.rip) : fetch t 6 = stubBytes op := by
  unfold fetch
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, stub_length]
  · intro i hi fit
    rw [List.getElem_map, List.getElem_range, pc]
    have away := (e.stubGrant op _ (offset_in (e.stubValid op) (i := i)
      (by change i < 6; rw [← stub_length op]; exact fit))).2.2
    change ¬ Writes s (stub op s.rip + BitVec.ofNat 64 i) at away
    rw [fr _ away, e.thunks _ _ fit, getElem!_pos (stubBytes op) i fit]

theorem jump_stub (e : Entry g ep s) (fr : Frame s t) (op : Operation)
    (live : t.ms = none) (pc : t.rip = stub op s.rip) :
    step (importInstruction (displacement op)) t = t.setRip (api s op) := by
  have value : t.mem.readSize .q (t.rip + 6#64 + (displacement op - 6)) = api s op := by
    rw [pc, BitVec.add_assoc, show 6#64 + (displacement op - 6) = displacement op by
      change 6#64 + (displacement op - 6#64) = _
      rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    apply read_word_unchanged
    intro j fit
    exact fr _ (e.slotGrant op _ (offset_in (e.iatValid op) fit)).2.2
  simp [importInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
    Cpu.setRipChecked]
  change (if canonical (t.mem.readSize .q (t.rip + 6#64 + (displacement op - 6))) then _ else _) = _
  rw [value, (e.targets op).1]
  simp [Cpu.setRip, live]
  exact value

end Discv5.ShellOpen.X86_64.Windows
