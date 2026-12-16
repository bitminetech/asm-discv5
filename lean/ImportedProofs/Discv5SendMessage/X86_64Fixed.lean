import ImportedProofs.Discv5SendMessage.X86_64Minor

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {base : Address} {next : Site} {child t : Cpu}


open PacketEncode.X86_64 (fixedRegs)

theorem copy_fixed {g} {trace}
    (run : PacketEncode.X86_64.CopyEffect g child t trace) :
    fixedRegs t = fixedRegs child :=
  by
    have h := congrArg fixedRegs run.keep
    exact h

theorem prefix_fixed {trace}
    (run : PrefixEffect (childPC base .storeBE) child t trace) :
    fixedRegs t = fixedRegs child := by
  have h := run.platform
  simp only [StoreBE.X86_64.keptExtras,Prod.mk.injEq] at h
  obtain ⟨fs,gs,xmm,csr,mmx,df,_⟩ := h
  exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))

theorem draw_fixed {sha disp g trace}
    (entry : Random.X86_64.Entry base sha disp child g)
    (run : Random.X86_64.Completed base sha disp g child t trace) :
    fixedRegs t = fixedRegs child := (run.native entry).platform

theorem direction (h : fixedRegs t = fixedRegs s)
    (start : s.flags.df = false) : t.flags.df = false :=
  (congrArg (fun z => z.2.2.2.2.2) h).trans start

end Discv5.SendMessage.X86_64
