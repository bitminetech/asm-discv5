import Proofs.Discv5ShellReceiveMacOSX86SingleOutput
import Proofs.Discv5ShellReceiveMacOSX86Cleanup
import Proofs.Discv5ShellReceiveMacOSQueue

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


def sp (s : Cpu) := s.regs.rsp - 264

/-- Protect all nonlocal bytes during setup, registration, and release.
The helper may use three more words below the fixed frame. -/
structure Outside (s : Cpu) (process : ProcessView) (a : Val) : Prop where
  localFrame : ApartBytes (sp s) a 216
  link : WordApart (sp s-8) a
  spill : WordApart (sp s-16) a
  helper : WordApart (sp s-24) a
  tls : ApartBytes process.errnoAddress a 4
  head : WordApart (process.thread+8) a

def Preserves (s : Cpu) (process : ProcessView) (m n : Mem) :=
  ∀ a, Outside s process a → n.read a = m.read a

structure Layout (s : Cpu) (process : ProcessView) : Prop where
  outside : ReturnOutside s
  protectedArea : Excludes s (Outside s process)
  socket : ∀ i < 8, Outside s process (s.regs.rdi + BitVec.ofNat 64 i)
  target : ∀ i ∈ intelImages, canonical (rebaseAddress s.rip i.trampoline) = true
  separate : ImportDisjoint s.rip (sp s-8)
  tls : ∀ i < 216, ApartBytes process.errnoAddress (sp s + BitVec.ofNat 64 i) 4
  head : ∀ i < 216, WordApart (process.thread+8) (sp s + BitVec.ofNat 64 i)
  threadLink : ∀ i < 8, WordApart (sp s-8) (process.thread+8+BitVec.ofNat 64 i)
  threadTLS : ∀ i < 8, ApartBytes process.errnoAddress (process.thread+8+BitVec.ofNat 64 i) 4
  cancel : sp s+168 ≠ 0

theorem Preserves.refl (s : Cpu) (process : ProcessView) (m : Mem) : Preserves s process m m :=
  fun _ _ => rfl

theorem Preserves.trans (d : Preserves s process m n) (e : Preserves s process n o) :
    Preserves s process m o := fun a h => (e a h).trans (d a h)

theorem Preserves.write {p : Val} (d : Preserves s process m n) (width : Size) (value : Val)
    (ok : ∀ a, Outside s process a → ApartBytes p a width.bytes) :
    Preserves s process m (n.writeSize width p value) :=
  fun a h => (writeN_outside _ _ _ _ _ (ok a h)).trans (d a h)

theorem Preserves.localWrite (d : Preserves s process m n) (off : Nat) (width : Size) (value : Val)
    (fits : off + width.bytes ≤ 216) :
    Preserves s process m (n.writeSize width (sp s + BitVec.ofNat 64 off) value) := by
  apply d.write
  intro a h i hi
  have free := h.localFrame (off+i) (by omega)
  rwa [BitVec.ofNat_add,← BitVec.add_assoc] at free

theorem Preserves.call (d : Preserves s process m n) (link : Val) :
    Preserves s process m (n.writeSize .q (sp s-8) link) := d.write _ _ fun _ h => h.link

theorem Preserves.errno (d : Preserves s process m n) (err : UInt32) :
    Preserves s process m (setErrno process n err) :=
  d.write .d _ (fun _ h => h.tls)

structure At (s : Cpu) (exports : String → Val) (u : Cpu) (pc : Nat) : Prop
    extends Context s exports u where
  site : u.rip = s.rip + BitVec.ofNat 64 pc

theorem preserved_context (a : Layout s process) (h : Context s exports u)
    (d : Preserves s process u.mem v.mem) (active : v.ms = none) (forward : v.flags.df = u.flags.df)
    (stack : v.regs.rsp = u.regs.rsp) (socket : v.regs.rbx = u.regs.rbx) (event : v.regs.r12 = u.regs.r12) :
    Context s exports v := by
  refine ⟨active,forward.trans h.forward,h.stable.preserved a.protectedArea d,stack.trans h.stack,
    socket.trans h.socket,event.trans h.event,?_⟩
  rw [socket]
  refine Eq.trans (read_word_unchanged _ ?_) h.descriptor
  rw [h.socket]
  exact fun i hi => d _ (a.socket i hi)

theorem At.retire (h : At s exports u pc) (outside : ReturnOutside s) (slot : Slot)
    (atPC : offset slot = pc) (ins : Instr) (code : instruction slot = ins) :
    Segment s.rip (continuation s) u [observe u ins] (step ins u) := by
  have site : u.rip = pcAt s.rip slot := by rw [pcAt,atPC,h.site]
  rw [← code]
  exact actual_step h.live (site ▸ outside _) h.stable.image _ site

end Timer

end Discv5.ShellReceive.MacOS.X86_64
