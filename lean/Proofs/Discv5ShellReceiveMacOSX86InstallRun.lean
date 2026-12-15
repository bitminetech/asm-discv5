import Proofs.Discv5ShellReceiveMacOSX86InstallBlock

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}


theorem install (h : At s exports u 110) (a : Layout s process)
    (thread : u.regs.rax = process.thread) :
    ∃ trace v, trace.length = 10 ∧ Segment s.rip (continuation s) u trace v ∧
      At s exports v 185 ∧ v.mem = linked s u.mem process.thread ∧ v.regs.r15 = u.regs.r15 := by
  obtain ⟨tr,k,run⟩ := (install_block a h).run a.outside
  rw [cleanup_installation u h.live] at run
  let v := installedCleanup u
  have mem : v.mem = linked s u.mem process.thread := by
    have callback : u.rip + 806 = s.rip+916 := by rw [h.site,BitVec.add_assoc];rfl
    unfold v installedCleanup
    dsimp only
    rw [thread,callback,h.stack]
    rfl
  have next : v.rip = s.rip + BitVec.ofNat 64 185 := by
    change u.rip + 75 = _
    rw [h.site,BitVec.add_assoc];rfl
  have delta : Preserves s process u.mem v.mem := by rw [mem];exact link_frame s u.mem process
  have state := preserved_context a h.toContext delta h.live rfl rfl rfl rfl
  exact ⟨tr,v,k,run,⟨state,next⟩,mem,rfl⟩

theorem Field.link {off len : Nat} (h : Field s off len m n) (a : Layout s process)
    (fit : off+len ≤ 176) :
    Field s off len m (linked s n process.thread) := by
  have t := h.store 200 .q process.thread (by omega) (by decide) (Or.inr (by omega))
  have f := t.store 176 .q (s.rip+916) (by omega) (by decide) (Or.inr fit)
  have b := f.store 208 .q 0 (by omega) (by decide) (Or.inr (by omega))
  have d := b.store 184 .q (sp s+160) (by omega) (by decide) (Or.inr (by omega))
  have g := d.store 192 .q ((beforeHead s n process.thread).readSize .q (process.thread+8))
    (by omega) (by decide) (Or.inr (by omega))
  exact g.thread a (sp s+176) (by omega)

theorem head_local (a : Layout s process) (m : Mem) (pos : Nat) (sz : Size)
    (v : Val) (bound : pos+sz.bytes ≤ 216) :
    (m.writeSize sz (sp s+BitVec.ofNat 64 pos) v).readSize .q (process.thread+8) =
    m.readSize .q (process.thread+8) := by
  apply read_word_unchanged
  intro i hi
  apply writeN_outside
  intro j hj eq
  apply a.head (pos+j) (by omega) i hi
  rw [BitVec.ofNat_add,← BitVec.add_assoc,eq]

theorem head_push (a : Layout s process) (m : Mem) (pc : Nat) :
    (pushed s pc m).readSize .q (process.thread+8) = m.readSize .q (process.thread+8) :=
  read_word_unchanged _ fun i hi => (a.threadLink i hi).read _ _

theorem initial_head (a : Layout s process) (m : Mem) :
    (beforeHead s m process.thread).readSize .q (process.thread+8) = m.readSize .q (process.thread+8) := by
  unfold beforeHead
  dsimp only
  refine Eq.trans (head_local a _ 184 .q _ (by decide)) ?_
  refine Eq.trans (head_local a _ 208 .q _ (by decide)) ?_
  refine Eq.trans (head_local a _ 176 .q _ (by decide)) ?_
  exact head_local a _ 200 .q _ (by decide)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
