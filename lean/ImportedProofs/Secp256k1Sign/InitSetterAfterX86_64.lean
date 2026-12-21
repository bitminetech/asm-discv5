import ImportedProofs.Secp256k1Sign.InitLeafX86_64
import ImportedProofs.Secp256k1Sign.InitRunsX86_64

namespace Discv5.Init.X86_64

open X86

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : LinkLayout} {f : Frame} {e : Edge}

theorem entry_after {g} {tr}
    (h : At f s (site e))
    (entry : EntrySet.X86_64.Entry g (invoke l f e s))
    (run : EntrySet.X86_64.Completed (invoke l f e s) t tr) : After f e t := by
  obtain ⟨pc,live,stack,regs⟩ :=
    _root_.X86_64.discv5_entry_set.equal.abi g _ t tr entry run
  have dir : t.flags.df = (invoke l f e s).flags.df :=
    (_root_.X86_64.discv5_entry_set.equal.effects g _ _ _ entry run).1
  change t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
  rw [h.stack,BitVec.sub_add_cancel] at stack
  exact ⟨⟨live,dir.trans h.direction,stack,regs.1.trans h.config,regs.2.1.trans h.stage,
    regs.2.2.1.trans h.output⟩,pc.trans (pushed l e f s)⟩

theorem endpoint_after {g} {tr}
    (h : At f s (site .endpoint))
    (entry : SetEndpoint.X86_64.Entry g (invoke l f .endpoint s))
    (run : SetEndpoint.X86_64.Completed g (invoke l f .endpoint s) t tr) : After f .endpoint t := by
  obtain ⟨pc,live,stack,regs,extras⟩ :=
    _root_.X86_64.discv5_set_endpoint.equal.abi g _ t tr entry run
  have dir : t.flags.df = (invoke l f .endpoint s).flags.df :=
    congrArg (fun a => a.2.2.2.2.2.1) extras
  change t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
  rw [h.stack,BitVec.sub_add_cancel] at stack
  exact ⟨⟨live,dir.trans h.direction,stack,regs.1.trans h.config,regs.2.1.trans h.stage,
    regs.2.2.1.trans h.output⟩,pc.trans (pushed l .endpoint f s)⟩

end Discv5.Init.X86_64
