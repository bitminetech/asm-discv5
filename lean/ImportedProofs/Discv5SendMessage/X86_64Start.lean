import ImportedProofs.Discv5SendMessage.X86_64Open

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.NodeAdd.X86_64 (spills)

def firstTrace (s : Cpu) (work : Address) :=
  (prologueTrace s 6 ++ [observe (afterPush s 6) (instructionAt 6)]) ++ (contextTrace s.rip work ++ flagTrace s.rip work)

def firstState (s : Cpu) (l : Layout) :=
  flagged (contextState s (frameState s) l.state) s.rip l.scratch.base


theorem opening (entry : SaveEntry s)
    (v : l.Valid i) (a : l.isa = .x86_64) (sp : l.sp = s.regs.rsp)
    (sep : CodeSeparate l code) (input : Inputs (byteView s.mem) l i)
    (work : s.regs.rdi = l.scratch.base) (peer : s.regs.rsi = l.target.base)
    (ep : s.regs.rdx = l.endpoint.base)
    (image : ∀ q, (callerCode s).Contains q → code q) :
    let t := firstState s l
    Replay s.rip (continuation s) s (firstTrace s l.scratch.base) t ∧
      Cursor s 13 t ∧ Live t l ∧
      Opening l i code (byteView s.mem) (byteView (frameState s).mem) (byteView t.mem) := by
  obtain ⟨same,ptr⟩ := save_data entry v a sp code input
  let c := contextState s (frameState s) l.state
  have effect := flag_effect (s := c) (held := (scope l code).protected) s.rip l.scratch.base
  have ready : Cursor s 7 (frameState s) :=
    ⟨(setup_cursor s).1,entry.running,afterPush_image entry 6 (by decide)⟩
  obtain ⟨run,cc⟩ := context_run entry ready ((setup_cursor s).2.2.2.2.1.trans work) ptr
  have loadedWork : c.regs.r15 = l.scratch.base := work
  obtain ⟨endRun,next⟩ := flag_run entry cc loadedWork
    (fun z hz h => flag_outside v sep z hz (image _ h))
  have top : (stack s).base = (spillsArea l).base := by unfold spillsArea; rw [sp]; rfl
  exact ⟨(setup entry).append (run.append endRun),next,
    ⟨work,peer,ep,rfl,rfl,(setup_cursor s).2.1.trans top⟩,open_flag v sep input same effect⟩

end Discv5.SendMessage.X86_64
