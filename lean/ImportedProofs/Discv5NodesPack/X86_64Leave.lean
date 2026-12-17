import ImportedProofs.Discv5NodesPack.X86_64LocalRules

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

theorem finish_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num n) 37 s)
     :
    Total (Step c initial) (Audit auth c initial) (.localOps .finish) s
      (Inv l code initial flag (.done n)) := by
  have h := w.regs
  have path := result_run o.entry (w.cursor o)
  let t := (result initial.rip s)
  have exit : Epilogue l initial t :=
    ⟨path.2.pc,h.sp,h.live,h.fixed⟩
  have value : t.regs.rax = num n :=
    h.packets
  obtain ⟨v,tail,mem,abi,ret⟩ := leave o exit w.mem.saved path.2.image
  have same : (byteView v.mem) = (byteView s.mem) := by
    rw [mem]; rfl
  refine local_step (path.1.append tail) ?_ (show Result l code initial n v from ?_)
  · rw [same]
    exact fun _ _ => rfl
  · refine ⟨abi,ret.trans value,?_,r,i,?_⟩
    · rw [same]
      exact w.mem.text
    · rw [same]
      exact w.mem.inputs

end Discv5.NodesPack.X86_64
