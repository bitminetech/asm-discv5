import Proofs.Discv5TimersARM64Saved
import ImportedProofs.Discv5Timers.ARM64Start

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (stack slot offset_in read_from_byte_grants continuation)
open Discv5.NodeFind.ARM64 (keptMachine)

theorem restore_frame (entry : SaveEntry initial)
    (area : own l = ⟨(stack initial).base,96⟩)
    (loaded : ImageLoaded initial.pc s.mem)
    (same : SameBytes (spilled initial) s.mem (own l))
    (read : ∀ a, (stack initial).Contains a → s.mem.canRead a 1 = true) :
    SavedFrame initial s.mem := by
  rw [area] at same
  refine ⟨loaded,fun k hk => same.word (8*k) (by change 8*k+8 ≤ 96; omega),?_⟩
  intro k hk
  apply read_from_byte_grants
  intro j hj
  apply read
  rw [Discv5.Bucket.ARM64.slot,BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)

theorem leave (o : Start l i b allocated code initial) (e : Pinned l i code initial .leave t)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = t.readReg64 .x0 := by
  have loaded := e.pc.image
  have saved : SameBytes (pushed initial 6).mem t.mem (own l) :=
    ⟨o.envelope.valid,fun q hit => e.frame q (.inr hit)⟩
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) o.entry o.parent loaded saved read
  have top := (e.sp).trans o.sp.symm
  have cur : AfterCursor initial 92 t := ⟨e.pc.pc,e.pc.live,restore,top⟩
  obtain ⟨v,path,pc,sp',live,mem,res,regs,r18,machine⟩ := finish o.entry cur
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

theorem leave_step (o : Start l i b allocated code initial) (h : Pinned l i code initial .leave s)
    (grant : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Pass c .leave s none := by
  obtain ⟨t,path,m,ret,_⟩ := leave o h grant
  refine read_step (op := .leave) trivial rfl path m ⟨ret,?_⟩
  rw [memory_eq m]
  exact h.text o

end Discv5.Timers.ARM64
