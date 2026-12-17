import ImportedProofs.Discv5NodesPack.ARM64LocalRules

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

theorem finish_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num n) 38 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c initial) (Audit c initial) (.localOps .finish) s
      (Inv l code initial flag (.done n)) := by
  have h := w.regs
  have path := result_run o.entry (w.cursor o g)
  let t := (result initial.pc s)
  have exit : Epilogue l initial t :=
    ⟨path.2.pc,h.sp,h.live,h.fixed⟩
  have value : t.readReg64 (.gpr 0) = num n :=
    h.packets
  obtain ⟨v,tail,mem,abi,ret⟩ := leave o exit w.mem.saved path.2.image read
  have same : v.mem = s.mem := by
    rw [mem]; rfl
  refine local_step (path.1.append tail) ?_ (show Result l code initial n v from ?_)
  · rw [same]
    exact fun _ _ => rfl
  · refine ⟨abi,ret.trans value,?_,r,i,?_⟩
    · rw [same]
      exact w.mem.text
    · rw [same]
      exact w.mem.inputs

end Discv5.NodesPack.ARM64
