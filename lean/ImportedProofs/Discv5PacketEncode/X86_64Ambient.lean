import ImportedProofs.Discv5PacketEncode.X86_64RegKeep

namespace Discv5.PacketEncode.X86_64

open Discv5.Baseline X86
open Discv5.NodeAdd.X86_64 (platformState)

set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

def Ambient (s t : Cpu) : Prop := platformState t = platformState s

variable {s t u : Cpu}

theorem Ambient.refl (s : Cpu) : Ambient s s := rfl

theorem Ambient.trans (first : Ambient s t) (second : Ambient t u) : Ambient s u :=
  Eq.trans second first

theorem Ambient.direction (h : Ambient s t) : t.flags.df = s.flags.df :=
  congrArg (fun v => v.2.2.1) (show platformState t = platformState s from h)

theorem copy_ambient {g tr} (effect : CopyEffect g s t tr) : Ambient s t :=
  (by have eq := congrArg platformState effect.keep; exact eq)

theorem sequence_ambient {base tr} (effect : SequenceEffect base s t tr) : Ambient s t := by
  have h := effect.platform
  simp only [StoreBE.X86_64.keptExtras,Prod.mk.injEq] at h
  simp only [Ambient,platformState,Prod.mk.injEq]
  exact ⟨h.1,h.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,h.2.2.1,h.2.2.2.2.1,h.2.2.2.1⟩

end Discv5.PacketEncode.X86_64
