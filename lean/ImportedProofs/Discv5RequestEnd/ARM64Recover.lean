import ImportedProofs.Discv5RequestEnd.ARM64Approach
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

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

theorem leave (o : Start l i book d code initial) (e : Pinned l code initial (sitePC initial.pc 64) t)
    (guard : Guard initial t)
    (read : ∀ q, (stack initial).Contains q → t.mem.canRead q 1 = true) :
    ∃ v, Replay initial.pc (continuation initial) t (finishTrace initial) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.readReg64 .x0 = t.readReg64 .x0 := by
  have loaded := o.loaded (e.text o) guard
  have saved : SameBytes (pushed initial 6).mem t.mem (own l) :=
    ⟨o.envelope.valid,fun q hit => e.frame q (.inr hit)⟩
  have eq : (pushed initial 6).mem = spilled initial := by
    unfold spilled privateSP
    exact (setup_cursor initial).2.2.1
  rw [eq] at saved
  have restore := restore_frame (s := t) o.entry o.parent loaded saved read
  have top := (e.sp).trans o.sp.symm
  have cur : AfterCursor initial 64 t := ⟨e.pc,e.live,restore,top⟩
  obtain ⟨v,path,pc,sp',live,mem,res,regs,r18,machine⟩ := finish o.entry cur
  have platform' := PacketEncode.ARM64.platform_of_kept machine r18
  exact ⟨v,path,mem,⟨pc,sp',live,regs,platform'.trans e.fixed⟩,res⟩

end Discv5.RequestEnd.ARM64
