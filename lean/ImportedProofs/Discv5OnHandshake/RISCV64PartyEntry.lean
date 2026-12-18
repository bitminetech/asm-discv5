import ImportedProofs.Discv5OnHandshake.RISCV64Call
import ImportedProofs.Discv5OnHandshake.Parties
import Equal.Discv5CopyRISCV64

namespace Discv5.OnHandshake.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.RISCV64 (Entry CodeLoaded LinuxBoundary Placement codeRegion pointer sourcePointer count link input output)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : Machine}

theorem party_args (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    s.regs.get? .x10 = some ((side.dst l).base) ∧
    s.regs.get? .x11 = some ((side.src l).base) ∧
    s.regs.get? .x12 = some (32) := by
  have h := call.args.2
  rw [Arguments,side.arguments work state] at h
  simpa only [actual,List.length_cons,List.length_nil,List.take_succ_cons,List.take_zero,
    List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] using h

structure CopyHost (base : Word) (l : Layout) (side : Party) (p : Placement) (s : Machine) : Prop where
  image : CodeLoaded p (childPC base (targetChild side.port)) s
  code : (codeRegion (childPC base (targetChild side.port))).Valid
  away : (codeRegion (childPC base (targetChild side.port))).Disjoint (narrow l.scratch)
  external : ¬(codeRegion (childPC base (targetChild side.port))).Contains (sitePC base (resumeSite side.port))
  aligned : (childPC base (targetChild side.port)).toNat % 4 = 0
  even : Sail.BitVec.access (sitePC base (resumeSite side.port)) 0 = 0#1
  executable : p.executable (sitePC base (resumeSite side.port))
  ram : LinuxBoundary p s (codeRegion (childPC base (targetChild side.port)))
    (narrow (side.src l)) (narrow (side.dst l))

theorem party_entry {p : Placement} (v : l.Valid d) (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side p s) : Entry p (childPC base (targetChild side.port)) s := by
  obtain ⟨dst,src,len⟩ := party_args call work state
  obtain ⟨read,write,sep⟩ := side.regions v
  obtain ⟨i,o⟩ := side.widths l
  have dest := (side.bounds v).2.1
  have lr : link s = sitePC base (resumeSite side.port) := by simp [link,call.link]
  have a : input s = narrow (side.src l) := by
    simp only [input,sourcePointer,src,count,len,Option.getD_some,narrow,i]; rfl
  have b : output s = narrow (side.dst l) := by
    simp only [output,pointer,dst,count,len,Option.getD_some,narrow,o]; rfl
  refine ⟨host.image,call.pc,?_,?_,?_,?_,host.code,?_,?_,?_,?_,host.aligned,
    ⟨_,call.sp,call.aligned⟩,?_,?_,?_,?_⟩
  · simp [pointer,dst]
  · simp [sourcePointer,src]
  · simp [count,len]
  · rw [lr]; exact call.link
  · rw [a]; exact read
  · rw [a,b]; exact sep
  · rw [b]; exact write
  · rw [b]; exact fun x h k => host.away x h (dest.2 x k)
  · rw [lr]; exact host.even
  · rw [lr]; exact host.executable
  · rw [lr]; exact host.external
  · rw [a,b]; exact host.ram

end Discv5.OnHandshake.RISCV64
