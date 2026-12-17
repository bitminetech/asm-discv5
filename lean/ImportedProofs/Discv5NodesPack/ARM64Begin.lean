import ImportedProofs.Discv5NodesPack.ARM64Count

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Here.begin_step (o : Start l I R flag code initial) (w : Here l code initial flag r i r.lo (num n) 13 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) :
    Replay initial.pc (continuation initial) s (beginGroupTrace initial.pc) (beginGroup initial.pc s) ∧
    Group l code initial flag r i 0 n 15 (beginGroup initial.pc s) ∧
    Unchanged l s.mem (beginGroup initial.pc s).mem := by
  have h := w.regs
  have path := beginGroup_run o.entry (w.cursor o g)
  have idx : ix r 0 = r.lo := rfl
  have len : bytes r 0 = 0 := by rfl
  refine ⟨path.1,⟨⟨path.2.pc,?_,w.mem.copy rfl⟩,h.idx,len.symm⟩,fun _ _ => rfl⟩
  rw [idx]
  exact ⟨h.work,
    h.idx,
    h.limit,
    h.mode,
    h.total,
    h.packets,
    h.fixed,
    h.sp,
    h.live⟩

end Discv5.NodesPack.ARM64
