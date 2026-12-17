import ImportedProofs.Discv5LookupAdvance.X86_64Pass
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open Bucket.X86_64 (read_write_word writeN_outside)

theorem pushed_link {q : Address} (o : Start l i peers d code initial) (h : Pinned l i code initial q s)
    (next : Address) :
    Temporary l code (byteView s.mem) (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) next)) := by
  have area := link_inside o.envelope o.space o.arch
  intro z _ free
  apply writeN_outside s.mem (s.regs.rsp-8#64) z next 8
  intro k hk eq
  apply free
  left
  apply area.2
  rw [eq,h.sp]
  exact mem_byte area.1 hk

structure DistanceInput (l : Layout) (i : Input) (j : Fin 16) (s : Cpu) : Prop where
  first : s.regs.rdi = (lookupArea l i.lookup).base
  second : s.regs.rsi = (candidateArea l i.lookup j).base

theorem dist_handoff (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.rip 40) s) :
    let u := lookup_distancesCall initial.rip s
    Handoff l code s u (childPC initial.rip .lookup_distances) (sitePC initial.rip 43) ∧
      DistanceInput l i j u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.lookup,h.atNode⟩⟩

structure StartInput (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (candidateArea l i.lookup j).base
  third : s.regs.rdx = (parameters l i j cand).kind
  fourth : s.regs.rcx = (parameters l i j cand).count
  fifth : s.regs.r8 = (parameters l i j cand).distances

theorem request_handoff (o : Start l i peers d code initial) (h : Focus l i code initial j progress (sitePC initial.rip 48) s)
    (packed : RequestRegs l i j cand s) :
    let u := request_startCall initial.rip s
    Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51) ∧
      StartInput l i j cand u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    read_write_word _ _ _,pushed_link o h.toPinned _⟩,⟨h.work,h.atNode,packed.1,packed.2.1,packed.2.2⟩⟩

structure DoneInput (l : Layout) (i : Input) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (lookupArea l i.lookup).base
  third : s.regs.rdx = i.found

theorem emit_handoff (o : Start l i peers d code initial) (h : Pinned l i code initial (sitePC initial.rip 63) s) :
    let u := emit_doneCall initial.rip i.found s
    Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67) ∧
      DoneInput l i u := by
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,h.sp,h.live,
    read_write_word _ _ _,pushed_link o h _⟩,⟨h.work,h.lookup,rfl⟩⟩

end Discv5.LookupAdvance.X86_64
