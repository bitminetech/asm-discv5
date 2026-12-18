import ImportedProofs.Discv5OnHandshake.ARM64Call
import ImportedProofs.Discv5OnHandshake.Parties
import Equal.Discv5CopyARM64
import Proofs.Discv5DeriveKeysARM64CopyRun

namespace Discv5.OnHandshake.ARM64
open Arm64
open SendMessage (Layout)
open OnMessagePacket (callSP)
open Discv5.Copy.ARM64 (Entry ImageLoaded size continuation source destination)
open DeriveKeys.ARM64 (ofWithin)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {side : Party} {s : State}

theorem party_args (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    s.readReg64 .x0 = (side.dst l).base ∧
    s.readReg64 .x1 = (side.src l).base ∧
    s.readReg64 .x2 = 32 := by
  have h := call.args.2
  rw [Arguments,side.arguments work state] at h
  simpa only [actual,List.length_cons,List.length_nil,List.take_succ_cons,List.take_zero,
    List.map_cons,List.map_nil,List.cons.injEq,Option.some.injEq,and_true] using h

structure CopyHost (base : Word) (l : Layout) (side : Party) (s : State) : Prop where
  image : Discv5.Copy.ARM64.ImageLoaded (childPC base (targetChild side.port)) s.mem
  code : (⟨childPC base (targetChild side.port),48⟩ : Crypto.Baseline.Region).Valid
  away : (⟨childPC base (targetChild side.port),48⟩ : Crypto.Baseline.Region).Disjoint l.scratch
  external : ¬(⟨childPC base (targetChild side.port),48⟩ : Crypto.Baseline.Region).Contains
    (sitePC base (resumeSite side.port))
  aligned : (sitePC base (resumeSite side.port)).toNat % 4 = 0
  executable : s.mem.canExec (sitePC base (resumeSite side.port)) 4 = true
  read : s.mem.canRead (side.src l).base 32 = true
  write : s.mem.canWrite (side.dst l).base 32 = true

theorem party_entry (v : l.Valid d) (call : AtChild base l q side.port s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (host : CopyHost base l side s) : Entry s := by
  obtain ⟨dst,src,len⟩ := party_args call work state
  obtain ⟨read,write,sep⟩ := side.bounds v
  obtain ⟨input,output⟩ := side.widths l
  have amount : size s = 32 := by rw [size,len]; rfl
  have link : continuation s = sitePC base (resumeSite side.port) := call.link
  refine ⟨⟨⟨?_,call.live,?_⟩, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.pc]; exact host.image
  · rw [call.pc,link]; exact fun h => host.external (ofWithin _ host.code h)
  · rw [dst,amount]; exact host.write
  · rw [src,amount]; exact host.read
  · intro p code hit
    rw [call.pc] at code
    rw [dst,amount,← output] at hit
    exact host.away p ⟨ofWithin _ host.code code,write.2 p (ofWithin _ write.1 hit)⟩
  · intro p a b
    rw [src,amount,← input] at a
    rw [dst,amount,← output] at b
    exact sep p ⟨ofWithin _ read.1 a,ofWithin _ write.1 b⟩
  · rw [call.pc]; exact host.code
  · rw [source,src,amount,← input]; exact read.1
  · rw [destination,dst,amount,← output]; exact write.1
  · rw [call.sp]; exact call.aligned
  · rw [link]; exact host.aligned
  · rw [link]; exact host.executable

end Discv5.OnHandshake.ARM64
