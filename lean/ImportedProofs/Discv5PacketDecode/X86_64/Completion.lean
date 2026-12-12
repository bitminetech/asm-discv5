import ImportedProofs.Discv5PacketDecode.X86_64.NativeSchedule
import ImportedProofs.Discv5PacketDecode.X86_64.SpillMemory

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event platformState)
open EthLibPacket.Networking.Discv5 (NodeId)

def returnStatus (accepted : Bool) : Val := if accepted then 0 else 6

structure Returned (initial out : Cpu) (accepted : Bool) : Prop where
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  status : out.regs.get .rax = returnStatus accepted
  rbx : out.regs.get .rbx = initial.regs.get .rbx
  rbp : out.regs.get .rbp = initial.regs.get .rbp
  r12 : out.regs.get .r12 = initial.regs.get .r12
  r13 : out.regs.get .r13 = initial.regs.get .r13
  r14 : out.regs.get .r14 = initial.regs.get .r14
  r15 : out.regs.get .r15 = initial.regs.get .r15

def exitEvents (base : Val) (initial : Cpu) (accepted : Bool) : List Event :=
  resultEvents base accepted ++ linearEvents (restore ++ [returnInst])
    {initial with rip := base + 741#64, regs := initial.regs.set .rsp (privateStack initial), ms := none}

theorem Entry.finish_result {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat)
    (accepted : Bool) (pc : s.rip = p.wrapper + (if accepted then 732#64 else 736#64))
    (live : s.ms = none) (stack : s.regs.get .rsp = privateStack initial)
    (images : Images p s)
    (saved : ∀ x, (spillRegion initial).Contains x → s.mem.read x = (savedMemory initial).read x)
    (link : ∀ x, (returnRegion initial).Contains x → s.mem.read x = initial.mem.read x) :
    ∃ out events, NativeSchedule p a peer tick s events out ∧ Returned initial out accepted ∧
      KeepsBorrowed (p.scope initial packet.size) s.mem.read out.mem.read ∧
      platformState out = platformState s ∧ events = (exitEvents p.wrapper initial accepted).map .scalar := by
  have status : ∃ trace prep, Replay p.wrapper p.calls a s trace prep ∧ prep.rip = p.wrapper + 741#64 ∧
      prep.regs.get .rax = returnStatus accepted ∧ prep.regs.get .rsp = s.regs.get .rsp ∧
      prep.mem = s.mem ∧ prep.ms = none ∧ trace = resultEvents p.wrapper accepted := by
    cases accepted
    · exact entry.failure_status pc live images
    · exact entry.success_status pc live images
  obtain ⟨first, prep, began, prepPC, status, prepSP, unchanged, alive, statusEvents⟩ := status
  have placed := prepSP.trans stack
  have spills := entry.spill_return_read (m := s.mem) saved link
  obtain ⟨last, ended, exit⟩ := entry.epilogue_replay prepPC alive placed (entry.replay_images images began)
  have serial := began.append ended
  have target : canonical (initial.mem.readSize .q (initial.regs.get .rsp)) = true := entry.returnedPC
  obtain ⟨pc, live, mem, sp, rax, rbx, rbp, r12, r13, r14, r15⟩ :=
    returned alive placed (unchanged.symm ▸ spills) target
  obtain ⟨memory, scheduled, held⟩ := entry.schedule_replay serial peer tick
  refine ⟨_, _, .scalar scheduled (.finish _ _), ⟨pc, live, sp, rax.trans status, rbx, rbp, r12,
    r13, r14, r15⟩, ?_, serial.platform, ?_⟩
  · exact fun x h => (held x h).trans (congrArg (fun m : Mem => m.read x) (mem.trans unchanged))
  · let layout := {initial with rip := p.wrapper + 741#64, regs := initial.regs.set .rsp (privateStack initial), ms := none}
    have beginExit := restore_public (t := layout) prepPC (by simpa [layout] using placed) alive rfl
    rw [List.append_nil, exitEvents, statusEvents, exit, beginExit]

end Discv5.PacketDecode.X86_64
