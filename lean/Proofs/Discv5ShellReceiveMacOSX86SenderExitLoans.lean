import Proofs.Discv5ShellReceiveMacOSX86SenderEdits
import Proofs.Discv5ShellReceiveMacOSX86IdleData

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.Bucket.X86_64 (spillAddress read_word_unchanged)

theorem LoadedAt.exit_image (h : LoadedAt s u exports l) (area : LoadArea watch s p)
    (idle : IdleArea watch s) (image : ExitImage s u.mem) :
    ExitImage s (changeBytes l.writes u).mem := by
  have words (k : Nat) (fit : k ≤ 6) :
      (changeBytes l.writes u).mem.readSize .q (spillAddress s k) = u.mem.readSize .q (spillAddress s k) :=
    read_word_unchanged _ fun j hj => h.support.outside u (fun m => idle.spills _ (.inl m) k fit j hj rfl)
  have link := words 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at link
  exact ⟨fun i hi => (h.support.outside u (fun m => area.code _ m i hi rfl)).trans (image.image i hi),
    ⟨link.trans image.saved.link,fun k hk => (words _ hk).trans (image.saved.regs k hk)⟩⟩

theorem LoadedAt.exit_loans (h : LoadedAt s u exports l) (area : LoadArea watch s p)
    (idle : IdleArea watch s) (a : OutputLoans s u) : OutputLoans s (changeBytes l.writes u) := by
  obtain ⟨_,regs,_,flags⟩ := exit_fields u l.writes
  exact ⟨h.exit_image area idle a.stable,by rw [regs];exact a.sp,by rw [flags];exact a.forward,
    a.outside,a.landing,a.target,a.valid,by rw [regs];exact a.header,by rw [regs];exact a.packet,
    by rw [regs];exact a.padding⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
