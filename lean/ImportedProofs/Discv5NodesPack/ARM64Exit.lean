import ImportedProofs.Discv5NodesPack.ARM64Recovery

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

structure Returned (initial t : State) : Prop where
  pc : t.pc = continuation initial
  sp : t.sp = initial.sp
  running : t.status = .Running
  saved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)
  fixed : fixedRegs t = fixedRegs initial

structure Epilogue (l : Layout) (initial t : State) : Prop where
  pc : t.pc = sitePC initial.pc 39
  sp : t.sp = level l
  live : t.status = .Running
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start l i r flag code initial) (e : Epilogue l initial t)
    (saved : SameBytes (pushed initial 6).mem t.mem (outer l))
    (loaded : ImageLoaded initial.pc t.mem)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = t.readReg64 .x0 := by
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) o.entry o.parent loaded saved read
  have top := (e.sp).trans o.sp.symm
  have cur : AfterCursor initial 39 t := ⟨e.pc,e.live,restore,top⟩
  obtain ⟨v,path,pc,sp',live,mem,res,regs,r18,machine⟩ := finish o.entry cur
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

end Discv5.NodesPack.ARM64
