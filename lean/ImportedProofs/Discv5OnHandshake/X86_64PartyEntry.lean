import ImportedProofs.Discv5OnHandshake.X86_64Call
import ImportedProofs.Discv5OnHandshake.Parties
import Equal.Discv5CopyX86_64
import Proofs.Discv5DeriveKeysX86_64CopyRun

namespace Discv5.OnHandshake.X86_64
open X86
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.X86_64 (Entry ImageLoaded Grants source destination code stack continuation)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : Cpu}

theorem party_args (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    s.regs.rdi = (side.dst l).base ∧
    s.regs.rsi = (side.src l).base ∧
    s.regs.rdx = 32 := by
  have h := call.args.2
  rw [Arguments,side.arguments work state] at h
  simpa only [actual,List.length_cons,List.length_nil,List.take_succ_cons,List.take_zero,
    List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] using h

structure CopyHost (base : Word) (l : Layout) (side : Party) (g : Grants) (s : Cpu) : Prop where
  image : Discv5.Copy.X86_64.ImageLoaded (childPC base (targetChild side.port)) s.mem
  code : (⟨childPC base (targetChild side.port),9⟩ : Baseline.Region).Valid
  away : (⟨childPC base (targetChild side.port),9⟩ : Baseline.Region).Disjoint (narrow l.scratch)
  external : ¬(⟨childPC base (targetChild side.port),9⟩ : Baseline.Region).Contains
    (sitePC base (resumeSite side.port))
  target : canonical (sitePC base (resumeSite side.port)) = true
  executable : g.executable (sitePC base (resumeSite side.port))
  text : ∀ a, (⟨childPC base (targetChild side.port),9⟩ : Baseline.Region).Contains a → g.executable a
  read : ∀ a, (side.src l).Contains a → g.readable a
  write : ∀ a, (side.dst l).Contains a → g.writable a
  slot : ∀ a, l.stack.Contains a → g.readable a

theorem party_entry {g : Grants} (v : l.Valid d) (arch : l.isa = .x86_64)
    (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side g s) : Entry g s := by
  obtain ⟨dst,src,len⟩ := party_args call work state
  obtain ⟨read,write,sep⟩ := side.regions v
  obtain ⟨input,output⟩ := side.widths l
  have dest := (side.bounds v).2.1
  have amount : s.regs.rdx.toNat = 32 := by rw [len]; rfl
  have link : continuation s = sitePC base (resumeSite side.port) := call.link
  have slot := link_region v arch
  have a : source s = narrow (side.src l) := by rw [source,src,amount,narrow,input]
  have b : destination s = narrow (side.dst l) := by rw [destination,dst,amount,narrow,output]
  refine ⟨?_,call.live,call.forward,?_,a.symm ▸ read,b.symm ▸ write,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [call.pc]; exact host.image
  · rw [code,call.pc]; exact host.code
  · rw [Discv5.Copy.X86_64.stack,call.sp]; exact slot.1
  · rw [a,b]; exact sep
  · rw [code,call.pc,b]; exact fun p h k => host.away p h (dest.2 p k)
  · rw [Discv5.Copy.X86_64.stack,call.sp,b]
    exact fun p h k => v.stackScratch p ⟨slot.2 p h,dest.2 p k⟩
  · rw [call.sp]; exact call.aligned
  · rw [link]; exact host.target
  · rw [link,code,call.pc]; exact host.external
  · rw [link]; exact host.executable
  · rw [code,call.pc]; exact host.text
  · rw [a]; exact host.read
  · rw [Discv5.Copy.X86_64.stack,call.sp]; exact fun p h => host.slot p (slot.2 p h)
  · rw [b]; exact host.write

end Discv5.OnHandshake.X86_64
